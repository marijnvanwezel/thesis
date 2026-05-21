From iris.heap_lang Require Import assert.

From zanaris.utils.iris Require Import llist.
From zanaris.mailbox Require Import mailbox.

Definition put : tag := 1.
Definition get : tag := 2.
Definition reply : tag := 3.

Definition full_future : val :=
  rec: "go" "self" "x" :=
    match: recv "self" #get with
      NONE => #()
    | SOME "user" =>
        send "user" #reply "x" ;;
        done "user" ;;
        "go" "self" "x"
    end.

Definition empty_future : val := λ: "self",
  match: recv "self" #put with
    NONE => assert: #false
  | SOME "x" => full_future "self" "x"
  end.

Definition spawn_future : val := λ: <>,
  let: "future" := new_mailbox #() in
  let: "handle" := clone "future" in
  let: "handle'" := clone "handle" in
  Fork (empty_future "future") ;;
  ("handle", "handle'").

Definition client : val := λ: <>,
  let: "p" := spawn_future #() in
  Fork (send (Fst "p") #put #42) ;;
  let: "self" := new_mailbox #() in
  send (Snd "p") #get (clone "self") ;;
  done (Snd "p") ;;
  recv "self" #reply.

(* Create version where [x] is in a reference. Look at Actris examples for some
inspiration. *)
Section proof.
  Context `{!heapGS Σ, !mailboxG Σ}.

  Definition self_pat := MSG reply.
  Definition future_pat := (MSG put) ⊙ ★(MSG get).

  Definition self_env Φ `{!∀ v, Persistent (Φ v)} : predTable Σ := PredTable {[ reply := λ v, (□(Φ v))%I ]}.
  Definition future_env Φ `{!∀ v, Persistent (Φ v)} : predTable Σ := PredTable {[
    put := λ v, (Φ v)%I;
    get := λ v, v ↣ <! (self_env Φ)> self_pat%I
  ]}.

  Lemma full_future_spec b Φ `{!∀ v, Persistent (Φ v)} v :
    {{{ b ↣ <? (future_env Φ)> (★(MSG get)) ∗ Φ v }}}
      full_future b v
    {{{ RET #(); True }}}.
  Proof.
    iIntros (Ψ) "[Hb #HP] HΨ".
    iLöb as "IH"; wp_rec.
    wp_smart_apply (recv_spec _ true with "[$Hb]")
      as (o) "[[-> _]|[Hb (%b'&->&Hb')]]"; eauto.
    { iPureIntro. apply pat_recursion_equiv. }
    - wp_pures. by iApply "HΨ".
    - wp_pures. setoid_replace (MSG reply) with (MSG reply ⊙ 𝟙); last first.
      { by rewrite pat_composition_empty_r. }
      wp_smart_apply (send_spec with "[$Hb']") as "Hb'"; eauto.
      wp_smart_apply (done_spec with "[$Hb']") as "_"; eauto.
      wp_pures. by iApply ("IH" with "Hb").
  Qed.

  Lemma empty_future_spec Φ `{!∀ v, Persistent (Φ v)} b :
    {{{ b ↣ <? (future_env Φ)> future_pat }}}
      empty_future b
    {{{ RET #(); True }}}.
  Proof.
    iIntros (Ψ) "Hb HΨ". wp_lam.
    wp_smart_apply (recv_spec (★(MSG get)) false with "[$Hb]")
      as (o) "[[? ?]|[Hb (%&->&HΦ)]]"; eauto. wp_pures.
    iDestruct "HΦ" as "#HΦ".
    wp_smart_apply (full_future_spec with "[$Hb]") as "_"; eauto.
    by iApply "HΨ".
  Qed.

  Lemma spawn_future_spec Φ `{!∀ v, Persistent (Φ v)} :
    {{{ True }}}
      spawn_future #()
    {{{ bput bgets, RET (bput, bgets)%V; 
            bput ↣ <! (future_env Φ)> MSG put
          ∗ bgets ↣ <! (future_env Φ)> ★(MSG get)
    }}}.
  Proof.
    iIntros (Ψ) "_ HΨ". wp_lam.
    wp_smart_apply (new_mailbox_spec (future_env Φ) with "[//]")
      as (brecv) "Hbrecv".
    wp_smart_apply (clone_spec_recv future_pat with "[$Hbrecv]")
      as (bsend) "[Hbrecv Hbsend]"; last rewrite pat_composition_empty_r.
    { apply pat_inhabited_composition_iff; split.
      - apply pat_inhabited_msg.
      - apply pat_inhabited_recursion. }
    wp_smart_apply (clone_spec_send with "Hbsend") as (bput) "[Hbput Hbgets]".
    wp_smart_apply (wp_fork with "[Hbrecv]").
    { iNext. by wp_smart_apply (empty_future_spec with "Hbrecv"). }
    wp_pures. iApply "HΨ". by iFrame.
  Qed.

  Lemma client_spec :
    {{{ True }}}
      client #()
    {{{ o, RET o; ⌜o = SOMEV #42⌝ }}}.
  Proof.
    iIntros (Ψ) "_ HΨ". wp_lam.
    wp_smart_apply (spawn_future_spec (λ v, ⌜v = #42⌝%I) with "[//]") as (??) "[Hbput Hbgets]".
    wp_smart_apply (wp_fork with "[Hbput]").
    { iNext. setoid_replace (MSG put) with (MSG put ⊙ 𝟙); last first.
      { by rewrite pat_composition_empty_r. }
      wp_smart_apply (send_spec with "[$Hbput]"); eauto. }
    wp_smart_apply (new_mailbox_spec (self_env (λ v, ⌜v = #42⌝%I)) with "[//]")
      as (self) "Hself".
    wp_smart_apply (clone_spec_recv self_pat with "[$Hself]")
      as (?) "[Hself1 Hself2]"; last rewrite pat_composition_empty_r.
    { apply pat_inhabited_msg. }
    wp_pures. rewrite pat_recursion_equiv send_choice_left; last first.
    { apply pat_inhabited_composition_iff; split.
      - apply pat_inhabited_msg.
      - apply pat_inhabited_recursion. }
    wp_smart_apply (send_spec with "[$Hbgets Hself2]") as "Hbgets"; eauto.
    rewrite pat_recursion_equiv send_choice_right; last first.
    { apply pat_inhabited_empty. }
    wp_smart_apply (done_spec with "[$Hbgets]") as "_".
    wp_smart_apply (recv_spec 𝟙 false with "[$Hself1]") as (o) "[[_ ?]|[_ (%v&->&HΦ)]]"; eauto.
    { iPureIntro. simpl. by rewrite pat_composition_empty_r. }
    iApply "HΨ". by iDestruct "HΦ" as %->.
  Qed.
End proof.
