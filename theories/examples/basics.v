From iris.heap_lang Require Import notation proofmode assert.
From iris.heap_lang.lib Require Import nondet_bool.

From zanaris.mailbox Require Import mailbox.
From zanaris.utils.iris Require Import unwrap.

Definition m : tag := 1.

(* This program sends [42] to a mailbox in a separate thread. *)
Definition prog1 : val := λ: <>,
  let: "b1" := new_mailbox #() in
  let: "b2" := clone "b1" in
  Fork (send "b2" #m #42 ;; done "b2") ;;
  recv "b1" #m.

(* This program sends a reference containing [42] to a mailbox in a separate
thread, and then deallocates that. *)
Definition prog2 : val := λ: <>,
  let: "b1" := new_mailbox #() in
  let: "b2" := clone "b1" in
  Fork (
    let: "l" := ref #42 in
    send "b2" #m "l" ;;
    done "b2"
  ) ;;
  let: "o" := recv "b1" #m in
  !(unwrap "o").

(* This program sends two messages with the same tag, but with a different
payload. *)
Definition prog_duplicate : val := λ: <>,
  let: "b" := new_mailbox #() in
  let: "b'" := clone "b" in
  Fork (
    send "b'" #m #42 ;;
    send "b'" #m #24 ;;
    done "b'"
  ) ;;
  match: recv "b" #m with
    NONE => assert: #false
  | SOME "v" => "v"
  end.

(* This programs loops in a thread and continuously sends [42]. *)
Definition prog_loop : val := λ: <>,
  let: "b" := new_mailbox #() in
  let: "b'" := clone "b" in
  Fork (
    (rec: "go" "b" :=
      send "b" #m #42 ;;
      "go" "b") "b'"
  ) ;;
  match: recv "b" #m with
    NONE => NONE
  | SOME "v" => recv "b" #m
  end.

Definition m1 : tag := 1.
Definition m2 : tag := 2.
Definition r : tag := 3.

Definition add_one_service : val := λ: <>,
  let: "b1" := new_mailbox #() in
  let: "b2" := clone "b1" in
  Fork (
    let: "o1" := recv "b1" #m1 in
    let: "n" := unwrap "o1" in
    let: "o2" := recv "b1" #r in
    let: "b" := unwrap "o2" in
    send "b" #m2 ("n" + #1) ;;
    done "b"
  ) ;; "b2".

(* This program receives a value, and sends back the same value with [1] added
to it. *)
Definition add_one_client : val := λ: <>,
  let: "b_add" := add_one_service #() in
  let: "b_self" := new_mailbox #() in
  send "b_add" #m1 #41 ;;
  send "b_add" #r (clone "b_self") ;;
  done "b_add" ;;
  recv "b_self" #m2.

Definition add_one_ref_service : val := λ: <>,
  let: "b1" := new_mailbox #() in
  let: "b2" := clone "b1" in
  Fork (
    let: "o1" := recv "b1" #m1 in
    let: "l" := unwrap "o1" in
    let: "o2" := recv "b1" #r in
    let: "b" := unwrap "o2" in
    "l" <- !"l" + #1 ;;
    send "b" #m2 "l" ;;
    done "b"
  ) ;; "b2".

(* This program receives a value, and sends back the same value with [1] added
to it. *)
Definition add_one_ref_client : val := λ: <>,
  let: "b_add" := add_one_ref_service #() in
  let: "b_self" := new_mailbox #() in
  let: "l" := ref #41 in
  send "b_add" #m1 "l" ;;
  send "b_add" #r (clone "b_self") ;;
  done "b_add" ;;
  ! (unwrap (recv "b_self" #m2)).

Definition negate_service : val := λ: <>,
  let: "b1" := new_mailbox #() in
  let: "b2" := clone "b1" in
  Fork (
    let: "o1" := recv "b1" #m1 in
    let: "v" := unwrap "o1" in
    let: "o2" := recv "b1" #r in
    let: "b" := unwrap "o2" in
    let: "negated" := if "v" then #false else #true in
    send "b" #m2 "negated" ;;
    done "b"
  ) ;; "b2".

Definition negate_random_client : val := λ: <>,
  let: "b_neg" := negate_service #() in
  let: "b_self" := new_mailbox #() in
  let: "v" := nondet_bool #() in
  send "b_neg" #m1 "v" ;;
  send "b_neg" #r (clone "b_self") ;;
  done "b_neg" ;;
  unwrap (recv "b_self" #m2).

Section basics. 
  Context `{!heapGS Σ, !mailboxG Σ}. 

  Definition prog1_env : predTable Σ := PredTable {[ m := λ v, ⌜v = #42⌝%I ]}.
  Lemma prog1_spec :
    {{{ True }}} prog1 #() {{{ RET (SOMEV #42); True }}}.
  Proof.
    iIntros (Ψ) "_ HΨ". wp_lam.
    wp_smart_apply (new_mailbox_spec prog1_env) as (b) "Hb1"; eauto.
    wp_smart_apply (clone_spec_recv (MSG m) with "Hb1") as (b') "[Hb1 Hb2]".
    { apply pat_inhabited_msg. }
    wp_smart_apply (wp_fork with "[Hb2]"); [iModIntro|].
    - setoid_replace (MSG m) with (MSG m ⊙ 𝟙); last first.
      { by rewrite pat_composition_empty_r. }
      wp_smart_apply (send_spec with "[$Hb2]") as "Hb2"; eauto.
      wp_smart_apply (done_spec with "[$Hb2]") as "_"; eauto.
    - wp_smart_apply (recv_spec _ false with "[$Hb1]")
        as (o) "[[_ ?]|[Hb (%v&->&HΦ)]]"; eauto.
      iDestruct "HΦ" as %->. by iApply "HΨ".
  Qed.

  Definition prog2_env : predTable Σ := PredTable {[
    m := λ v, (∃ (l : loc), ⌜#l = v⌝ ∗ l ↦ #42)%I
  ]}.

  Lemma prog2_spec :
    {{{ True }}} prog2 #() {{{ RET #42; True }}}.
  Proof.
    iIntros (Ψ) "_ HΨ". wp_lam.
    wp_smart_apply (new_mailbox_spec prog2_env) as (b) "Hb1"; eauto.
    wp_smart_apply (clone_spec_recv (MSG m) with "Hb1") as (b') "[Hb1 Hb2]".
    { apply pat_inhabited_msg. }
    wp_smart_apply (wp_fork with "[Hb2]"); [iModIntro|].
    - wp_alloc l as "Hl".
      setoid_replace (MSG m) with (MSG m ⊙ 𝟙); last first.
      { by rewrite pat_composition_empty_r. }
      wp_smart_apply (send_spec with "[Hl $Hb2]") as "Hb2"; eauto.
      { iExists l. eauto with iFrame. }
      wp_smart_apply (done_spec with "[$Hb2]") as "_"; eauto.
    - wp_smart_apply (recv_spec _ false with "[$Hb1]")
        as (o) "[[_ ?]|[Hb (%v&->&HΦ)]]"; eauto.
      iDestruct "HΦ" as (l) "[<- Hl]".
      wp_smart_apply (unwrap_spec) as "_"; eauto.
      wp_load. by iApply "HΨ".
  Qed.
  
  Definition prog_duplicate_env : predTable Σ := PredTable {[
    m := λ v, (⌜v = #42 ∨ v = #24⌝)%I
  ]}.

  Lemma prog_duplicate_spec :
    {{{ True }}} prog_duplicate #() {{{ (v : val), RET v; ⌜v = #42 ∨ v = #24⌝ }}}.
  Proof.
    iIntros (Ψ) "_ HΨ". wp_lam.
    wp_smart_apply (new_mailbox_spec prog_duplicate_env) as (b) "Hb"; eauto.
    wp_smart_apply (clone_spec_recv (MSG m ⊙ MSG m) with "Hb") as (b1) "[Hb Hb1]".
    { apply pat_inhabited_composition_iff; split; apply pat_inhabited_msg. }
    rewrite pat_composition_empty_r.
    wp_smart_apply (wp_fork with "[Hb1]"); [iModIntro|].
    - wp_smart_apply (send_spec with "[$Hb1]") as "Hb1"; eauto.
      setoid_replace (MSG m) with (MSG m ⊙ 𝟙); last first.
      { by rewrite pat_composition_empty_r. }
      wp_smart_apply (send_spec with "[$Hb1]") as "Hb1"; eauto.
      wp_smart_apply (done_spec with "[$Hb1]") as "_"; eauto.
    - wp_smart_apply (recv_spec _ false with "[$Hb]")
        as (o) "[[_ ?]|[Hb (%v&->&HΦ)]]"; eauto. wp_pures.
      by iApply "HΨ".
  Qed.
  
  Definition prog_loop_env : predTable Σ := PredTable {[
    m := λ v, (⌜v = #42⌝)%I
  ]}.
  
  Lemma prog_loop_spec :
    {{{ True }}}
      prog_loop #()
    {{{ o, RET o; ⌜o = SOMEV #42 ∨ o = NONEV⌝ }}}.
  Proof.
    iIntros (Ψ) "_ HΨ". wp_lam.
    wp_smart_apply (new_mailbox_spec prog_loop_env) as (b) "Hb"; eauto.
    wp_smart_apply (clone_spec_recv (★MSG m) with "Hb") as (b1) "[Hb Hb1]".
    { apply pat_inhabited_recursion. }
    rewrite pat_composition_empty_r.
    wp_smart_apply (wp_fork with "[Hb1]"); [iModIntro|].
    - wp_pures. iLöb as "IH". rewrite pat_recursion_equiv.
      iDestruct (send_choice_left with "Hb1") as "Hb1".
      { apply pat_inhabited_composition_iff; split; [apply pat_inhabited_msg|apply pat_inhabited_recursion]. }
      wp_smart_apply (send_spec with "[$Hb1]") as "Hb1"; eauto. wp_pures.
      iApply "IH". by rewrite -pat_recursion_equiv.
    - rewrite pat_recursion_equiv.
      wp_smart_apply (recv_spec _ true with "[$Hb]")
        as (o) "[[-> ?]|[Hb (%&->&HΦ)]]"; eauto.
      { wp_pures. iApply "HΨ"; eauto. }
      rewrite pat_recursion_equiv. iClear "HΦ".
      wp_smart_apply (recv_spec _ true with "[$Hb]")
        as (o) "[[-> ?]|[Hb (%&->&HΦ)]]"; eauto.
      { iApply "HΨ"; eauto. }
      iApply "HΨ". iDestruct "HΦ" as %->; eauto.
  Qed.
  
  Definition add_one_client_env (x : nat) : predTable Σ := PredTable {[
    m2 := λ v, (⌜v = #(x + 1)⌝)%I
  ]}.
  Definition add_one_service_env (x : nat) : predTable Σ := PredTable {[
    m1 := λ v, (⌜v = #x⌝)%I;
    r := λ v, (v ↣ <! (add_one_client_env x)> MSG m2)%I
  ]}.
  
  Lemma add_one_service_spec x :
    {{{ True }}}
      add_one_service #()
    {{{ b, RET b; b ↣ <! (add_one_service_env x)> (MSG m1 ⊙ MSG r) }}}.
  Proof.
    iIntros (Ψ) "_ HΨ". wp_lam.
    wp_smart_apply (new_mailbox_spec (add_one_service_env x)) as (b1) "Hb1"; eauto.
    wp_smart_apply (clone_spec_recv (MSG m1 ⊙ MSG r) with "Hb1") as (b2) "[Hb1 Hb2]".
    { apply pat_inhabited_composition_iff; split; apply pat_inhabited_msg. }
    wp_smart_apply (wp_fork with "[Hb1]"); [iModIntro|].
    - rewrite pat_composition_empty_r.
      wp_smart_apply (recv_spec _ false with "[$Hb1]")
        as (o) "[[-> ?]|[Hb1 (%&->&HΦ)]]"; eauto.
      rewrite <- pat_composition_empty_r.
      wp_smart_apply (unwrap_spec) as "_"; eauto.
      wp_smart_apply (recv_spec _ false with "[$Hb1]")
        as (o) "[[-> ?]|[Hb1 (%&->&HΦ2)]]"; eauto.
      iDestruct "HΦ" as %->. wp_pures.
      wp_smart_apply (unwrap_spec) as "_"; eauto.
      setoid_replace (MSG m2) with (MSG m2 ⊙ 𝟙); last first.
      { by rewrite pat_composition_empty_r. }
      wp_smart_apply (send_spec with "[$HΦ2]") as "Hb"; eauto.
      wp_smart_apply (done_spec with "[$Hb]") as "_"; eauto.
    - wp_pures. by iApply "HΨ".
  Qed.

  Lemma add_one_client_spec :
    {{{ True }}}
      add_one_client #()
    {{{ o, RET o; ⌜o = SOMEV #42⌝ }}}.
  Proof.
    iIntros (Ψ) "_ HΨ". wp_lam.
    wp_smart_apply (add_one_service_spec 41) as (b) "Hb"; eauto.
    wp_smart_apply (new_mailbox_spec (add_one_client_env 41)) as (bself) "Hbself"; eauto.
    wp_smart_apply (send_spec with "[$Hb]") as "Hb"; eauto.
    wp_smart_apply (clone_spec_recv (MSG m2) with "Hbself") as (?) "[Hbself Hb2]"; eauto.
    { apply pat_inhabited_msg. }
    setoid_replace (MSG r) with (MSG r ⊙ 𝟙); last first.
    { by rewrite pat_composition_empty_r. }
    wp_smart_apply (send_spec with "[$Hb Hb2]") as "Hb"; eauto.
    wp_smart_apply (done_spec with "Hb") as "_"; eauto.
    wp_smart_apply (recv_spec _ false with "[$Hbself]")
      as (o) "[[-> ?]|[Hb (%&->&HΦ)]]"; eauto.
    iDestruct "HΦ" as %->. by iApply "HΨ".
  Qed.
  
  Definition add_one_ref_client_env (x : nat) : predTable Σ := PredTable {[
    m2 := λ v, (∃ (l : loc), ⌜v = #l⌝ ∗ l ↦ #(x + 1))%I
  ]}.
  Definition add_one_ref_service_env (x : nat) : predTable Σ := PredTable {[
    m1 := λ v, (∃ (l : loc), ⌜v = #l⌝ ∗ l ↦ #x)%I;
    r := λ v, (v ↣ <! (add_one_ref_client_env x)> MSG m2)%I
  ]}.
  
  Lemma add_one_ref_service_spec x :
    {{{ True }}}
      add_one_ref_service #()
    {{{ b, RET b; b ↣ <! (add_one_ref_service_env x)> (MSG m1 ⊙ MSG r) }}}.
  Proof.
    iIntros (Ψ) "_ HΨ". wp_lam.
    wp_smart_apply (new_mailbox_spec (add_one_ref_service_env x)) as (b1) "Hb1"; eauto.
    wp_smart_apply (clone_spec_recv (MSG m1 ⊙ MSG r) with "Hb1") as (b2) "[Hb1 Hb2]".
    { apply pat_inhabited_composition_iff; split; apply pat_inhabited_msg. }
    wp_smart_apply (wp_fork with "[Hb1]"); [iModIntro|].
    - rewrite pat_composition_empty_r.
      wp_smart_apply (recv_spec _ false with "[$Hb1]")
        as (o) "[[-> ?]|[Hb1 (%&->&HΦ)]]"; eauto.
      rewrite <- pat_composition_empty_r.
      wp_smart_apply (unwrap_spec) as "_"; eauto.
      wp_smart_apply (recv_spec _ false with "[$Hb1]")
        as (o) "[[-> ?]|[Hb1 (%&->&HΦ2)]]"; eauto.
      iDestruct "HΦ" as (l) "[-> Hl]". wp_pures.
      wp_smart_apply (unwrap_spec) as "_"; eauto.
      setoid_replace (MSG m2) with (MSG m2 ⊙ 𝟙); last first.
      { by rewrite pat_composition_empty_r. }
      wp_pures. wp_load. wp_store.
      wp_smart_apply (send_spec with "[Hl $HΦ2]") as "Hb"; eauto.
      { simpl. iExists l. eauto. }
      wp_smart_apply (done_spec with "[$Hb]") as "_"; eauto.
    - wp_pures. by iApply "HΨ".
  Qed.

  Lemma add_one_ref_client_spec :
    {{{ True }}}
      add_one_ref_client #()
    {{{ RET #42; True }}}.
  Proof.
    iIntros (Ψ) "_ HΨ". wp_lam.
    wp_smart_apply (add_one_ref_service_spec 41) as (b) "Hb"; eauto.
    wp_smart_apply (new_mailbox_spec (add_one_ref_client_env 41)) as (bself) "Hbself"; eauto.
    wp_alloc l as "Hl".
    wp_smart_apply (send_spec with "[Hl $Hb]") as "Hb"; eauto.
    { simpl. iExists l. eauto. }
    wp_smart_apply (clone_spec_recv (MSG m2) with "Hbself") as (?) "[Hbself Hb2]"; eauto.
    { apply pat_inhabited_msg. }
    setoid_replace (MSG r) with (MSG r ⊙ 𝟙); last first.
    { by rewrite pat_composition_empty_r. }
    wp_smart_apply (send_spec with "[$Hb Hb2]") as "Hb"; eauto.
    wp_smart_apply (done_spec with "Hb") as "_"; eauto.
    wp_smart_apply (recv_spec _ false with "[$Hbself]")
      as (o) "[[-> ?]|[Hb (%&->&HΦ)]]"; eauto.
    iDestruct "HΦ" as (l') "[-> Hl]". wp_pures.
    wp_smart_apply (unwrap_spec with "[//]") as "_". wp_load.
    by iApply "HΨ".
  Qed.
End basics.
