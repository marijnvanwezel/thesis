From iris.base_logic Require Import lib.token.
From iris.heap_lang Require Import notation proofmode assert par.

From zanaris.mailbox Require Import mailbox.
From zanaris.utils.iris Require Import unwrap.

Definition release_tag : tag := 1.
Definition acquire_tag : tag := 2.
Definition reply_tag : tag := 3.

Definition lock : val := rec: "done_lock" "self" :=
  let: "busy_lock" := (λ: "owner",
    send "owner" #reply_tag (clone "self") ;;
    done "owner" ;;
    unwrap (recv "self" #release_tag) ;;
    "done_lock" "self"
  ) in
  match: recv "self" #acquire_tag with
    NONE => #()
  | SOME "owner" => "busy_lock" "owner"
  end.

Definition release : val := λ: "lock",
  send "lock" #release_tag #() ;;
  done "lock".
Definition acquire : val := λ: "lock",
  let: "b" := new_mailbox #() in
  send "lock" #acquire_tag (clone "b") ;;
  unwrap (recv "b" #reply_tag).
Definition newlock : val := λ: <>,
  let: "lock" := new_mailbox #() in
  let: "handle" := clone "lock" in
  Fork (lock "lock") ;;
  "handle".

Definition lock_client : val := λ: <>,
  let: "l" := ref #0 in
  let: "lk1" := newlock #() in
  let: "lk2" := clone "lk1" in
  let: "lk3" := clone "lk1" in
  (
    let: "lkh" := acquire "lk2" in
    "l" <- !"l" + #2 ;;
    release "lkh"
  ) ||| (
    let: "lkh" := acquire "lk3" in
    "l" <- !"l" + #2 ;;
    release "lkh"
  ) ;;
  let: "lkh" := acquire "lk1" in
  let: "v" := !"l" in
  release "lkh" ;; "v".

Section proof.
  Context `{!heapGS Σ, !mailboxG Σ, !spawnG Σ}.

  Definition lock_env_aux (P : iProp Σ) (env : predTable Σ) : predTable Σ := PredTable {[
    release_tag := λ _, P%I;
    reply_tag := λ lk, (P ∗ lk ↣ <! env> (MSG release_tag))%I;
    acquire_tag := λ lk, lk ↣ <! env> (MSG reply_tag)%I
  ]}.
  Local Instance lock_env_aux_contractive P :
    Contractive (lock_env_aux P : predTableO → predTableO).
  Proof.
    solve_proper_prepare; f_equiv.
    do 2 (apply: gmap.insert_ne; first solve_proper).
    apply: gmap.singleton_ne. solve_proper.
  Qed.
  Definition lock_env P : predTable Σ := fixpoint (lock_env_aux P).
  Lemma lock_env_unfold P : lock_env P ≡ lock_env_aux P (lock_env P).
  Proof. apply fixpoint_unfold. Qed.

  Definition locked lk P : iProp Σ := lk ↣ <! (lock_env P)> (MSG release_tag).
  Definition is_lock lk P : iProp Σ := lk ↣ <! (lock_env P)> ★(MSG acquire_tag).

  Lemma clone_lock_spec lk P :
    {{{ is_lock lk P }}}
      clone lk
    {{{ lk', RET lk'; is_lock lk P ∗ is_lock lk' P }}}.
  Proof.
    iIntros (Φ) "Hlk HΦ". 
    iUnfold is_lock in "Hlk".
    rewrite pat_recursion_composition_twice.
    wp_smart_apply (clone_spec_send with "Hlk") as (lk') "[Hlk Hlk']".
    iApply "HΦ". iFrame.
  Qed.

  Lemma lock_spec b P :
    {{{ P ∗ b ↣ <? (lock_env P)> ★(MSG acquire_tag) }}}
      lock b
    {{{ RET #(); True }}}.
  Proof.
    iIntros (Ψ) "[HP Hb] HΨ". iLöb as "IH".
    wp_rec. wp_pures. rewrite pat_recursion_equiv.
    iEval (rewrite lock_env_unfold) in "Hb".
    wp_smart_apply (recv_spec _ true with "[$Hb //]").
    { done. }
    iIntros (o) "[[-> _]|[Hb (%bsend&->&Hbsend)]]".
    { wp_pures. by iApply "HΨ". }
    wp_smart_apply (clone_spec_recv (MSG release_tag) with "[$Hb]") as (brelease) "[Hrecv Hbrelease]".
    { apply pat_inhabited_msg. }
    setoid_replace (MSG reply_tag) with (MSG reply_tag ⊙ 𝟙); last first.
    { by rewrite pat_composition_empty_r. }
    iEval (rewrite lock_env_unfold) in "Hbsend".
    iEval (rewrite -lock_env_unfold) in "Hbrelease".
    wp_smart_apply (send_spec _ _ (λ lk, (P ∗ locked lk P)%I)
      with "[HP Hbrelease $Hbsend]") as "Hbsend"; eauto.
    { iFrame. }
    wp_smart_apply (done_spec with "[$Hbsend]") as "_".
    wp_smart_apply (recv_spec _ false  with "[$Hrecv]")
      as (o) "[[-> ?]|[Hb (%&->&HΦ)]]"; eauto.
    wp_smart_apply (unwrap_spec with "[//]") as "_".
    iEval (rewrite -lock_env_unfold) in "Hb".
    wp_pures. iApply ("IH" with "[$HΦ] [Hb]").
    { by iEval (rewrite pat_recursion_equiv) in "Hb". }
    iApply "HΨ".
  Qed.

  Lemma newlock_spec P :
    {{{ P }}}
      newlock #()
    {{{ lk, RET lk; is_lock lk P }}}.
  Proof.
    iIntros (Ψ) "HP HΨ". wp_lam.
    wp_smart_apply (new_mailbox_spec (lock_env P) with "[//]") as (brecv) "Hbrecv".
    wp_smart_apply (clone_spec_recv (★(MSG acquire_tag)) with "[$Hbrecv]") as (bsend) "[Hbrecv Hbsend]".
    { apply pat_inhabited_recursion. }
    wp_smart_apply (wp_fork with "[HP Hbrecv]").
    { iNext. rewrite pat_composition_empty_r.
      by wp_smart_apply (lock_spec with "[HP $Hbrecv]"). }
    wp_pures. by iApply "HΨ".
  Qed.

  Lemma acquire_spec P lk :
    {{{ is_lock lk P }}}
      acquire lk
    {{{ lk, RET lk; P ∗ locked lk P }}}.
  Proof.
    iIntros (Ψ) "Hlk HΨ". wp_lam.
    wp_smart_apply (new_mailbox_spec (lock_env P) with "[//]") as (b) "Hb".
    wp_smart_apply (clone_spec_recv (MSG reply_tag) with "[$Hb]") as (breply) "[Hb Hbreply]".
    { apply pat_inhabited_msg. }
    unfold is_lock. rewrite pat_recursion_equiv.
    iDestruct (send_choice_left with "Hlk") as "Hlk".
    { apply pat_inhabited_composition_iff; split.
      - apply pat_inhabited_msg.
      - apply pat_inhabited_recursion. }
    iEval (rewrite lock_env_unfold) in "Hlk".
    wp_smart_apply (send_spec _ _ with "[$Hlk Hbreply]") as "Hlk"; eauto.
    iEval (rewrite lock_env_unfold) in "Hb".
    wp_smart_apply (recv_spec _ false with "[$Hb]")
      as (o) "[[-> ?]|[Hb (%&->&HΦ)]]"; eauto.
    iDestruct "HΦ" as "[HP Hbrelease]".
    wp_smart_apply (unwrap_spec with "[//]") as "_".
    iApply "HΨ". by iFrame.
  Qed.

  Lemma release_spec P lk :
    {{{ P ∗ locked lk P }}}
      release lk
    {{{ RET #(); True }}}.
  Proof.
    iIntros (Ψ) "[HP Hb] HΨ". wp_lam.
    unfold locked. setoid_replace (MSG release_tag) with (MSG release_tag ⊙ 𝟙); last first.
    { by rewrite pat_composition_empty_r. }
    iEval (rewrite lock_env_unfold) in "Hb".
    wp_smart_apply (send_spec with "[$Hb HP]") as "Hb"; eauto.
    wp_smart_apply (done_spec with "[$Hb]") as "_".
    by iApply "HΨ".
  Qed.

  Definition lock_client_inv l : iProp Σ := ∃ (n : Z), l ↦ #n ∗ ⌜Zeven n⌝.
  Lemma lock_client_spec :
    {{{ True }}}
      lock_client #()
    {{{ n, RET #n; ⌜Zeven n⌝ }}}.
  Proof.
    iIntros (Φ) "_ HΦ". wp_lam.
    wp_alloc l as "Hl".
    wp_smart_apply (newlock_spec (lock_client_inv l) with "[$Hl]") as (lk1) "Hlk1".
    wp_smart_apply (clone_lock_spec with "Hlk1") as (lk2) "[Hlk1 Hlk2]".
    wp_smart_apply (clone_lock_spec with "Hlk1") as (lk3) "[Hlk1 Hlk3]".
    wp_smart_apply (wp_par (λ _, True%I) (λ _, True%I) with "[Hlk2] [Hlk3]").
    - wp_smart_apply (acquire_spec with "[$Hlk2]") as (lk) "[Hinv Hlkd]".
      iDestruct "Hinv" as (n) "[Hl %Heven]".
      wp_load. wp_store.
      wp_smart_apply (release_spec with "[$Hlkd $Hl]").
      { iPureIntro. by apply Zeven_plus_Zeven. }
      done.
    - wp_smart_apply (acquire_spec with "[$Hlk3]") as (lk) "[Hinv Hlkd]".
      iDestruct "Hinv" as (n) "[Hl %Heven]".
      wp_load. wp_store.
      wp_smart_apply (release_spec with "[$Hlkd $Hl]").
      { iPureIntro. by apply Zeven_plus_Zeven. }
      done.
    - iIntros (v1 v2) "_ !>". wp_seq.
      wp_smart_apply (acquire_spec with "[$Hlk1]") as (lk) "[Hinv Hlkd]".
      iDestruct "Hinv" as (n) "[Hl %Heven]".
      wp_load.
      wp_smart_apply (release_spec with "[$Hlkd $Hl]") as "_".
      { done. }
      wp_pures. by iApply "HΦ".
  Qed.
End proof.