From iris.algebra Require Import auth excl_auth gset list.
From iris.base_logic Require Import lib.ghost_var.
From iris.heap_lang Require Import notation lib.spin_lock.

From zanaris.mailbox Require Export pattern table tag.
From zanaris.utils.iris Require Export decide llist.
From zanaris.utils.logic Require Import list gmultiset.

Local Existing Instance spin_lock.

Section definitions.
  (** * Create a new mailbox. *)
  Definition new_mailbox : val := λ: <>,
    let: "l" := lnil #() in
    let: "rc" := ref #1%nat in
    let: "lk" := newlock #() in
    (("l", "rc"), "lk").

  (** * Send a message [m] with tag [t] to mailbox [b]. *)
  Definition send : val := λ: "b" "t" "m",
    let: "lk" := Snd "b" in
    acquire "lk" ;;
    let: "rc" := Snd (Fst "b") in
    let: "l" := Fst (Fst "b") in
    let: "p" := ("t", "m") in
    lpush_back "l" "p" ;;
    release "lk".

  (** * Clone the mailbox [b] by incrementing its reference count by one. *)
  Definition clone : val := λ: "b",
    let: "lk" := Snd "b" in
    acquire "lk" ;;
    let: "rc" := Snd (Fst "b") in
    "rc" <- !"rc" + #1%nat ;;
    release "lk" ;; "b".
  
  (** * Signal that we are done using the mailbox [b] by decrementing its
  reference count by one. *)
  Definition done : val := λ: "b",
    let: "lk" := Snd "b" in
    acquire "lk" ;;
    let: "rc" := Snd (Fst "b") in
    "rc" <- !"rc" - #1%nat ;;
    release "lk".

  (** * Try to receive a message with tag [t] from mailbox [b]. This function
  will return the following:

  - [SOME (SOME m)]: There is a matching message [m] in the mailbox.
  - [SOME NONE]:     There is no matching message in the mailbox, and there will
                     never be one in the future, because there are no more
                     senders.
  - [NONE]:          There is no matching message in the mailbox, but there
                     might be one in the future. *)
  Definition try_recv : val := λ: "b" "t",
    let: "lk" := Snd "b" in
    acquire "lk" ;;
    let: "l" := Fst (Fst "b") in
    let: "o" := lfind_and_remove_first (λ: "p", Fst "p" = "t") "l" in
    let: "rc" := Snd (Fst "b") in
    let: "r" := match: "o" with
      SOME "p" => SOME (SOME (Snd "p"))
    | NONE =>
        if: !"rc" = #1
          then SOME NONE
          else NONE
    end in
    release "lk" ;; "r".

  (** * Receive a message with tag [t] from mailbox [b]. This function blocks
  when there is no message with tag [t] in the mailbox, and it is possible for
  more message to be sent (e.g. there is at least one sender). This function
  will return the following:

  - [SOME m]: There is a matching message [m] in the mailbox.
  - [NONE]:   There is no matching message in the mailbox, and there will never
              be one in the future, because there are no more senders. *)
  Definition recv : val :=
    rec: "go" "b" "t" :=
      match: try_recv "b" "t" with
        SOME "o" => "o"
      | NONE => "go" "b" "t"
      end.

End definitions.

Inductive capability := Recv (* <?> *) | Send (* <!> *).
Definition tagged t (msg : tag * val) := msg.1 = t.

Instance tagged_dec t msg : Decision (tagged t msg).
Proof. unfold tagged. solve_decision. Qed.

(** The cameras/functors we need. *)
Class mailboxG Σ := MailboxG {
  mailboxG_lockG :: lockG Σ;
  mailboxG_inG_authR_gset :: inG Σ (authR (gset_disjUR gname));
  mailboxG_inG_authR_gname :: inG Σ (excl_authR gnameO);
  mailboxG_inG_authR_pat :: inG Σ (excl_authR patO);
  mailboxG_inG_agreeR :: inG Σ (agreeR patO);
  mailboxG_ghostG_gmultiset :: ghost_varG Σ (gmultiset tag)
}.
Definition mailboxΣ : gFunctors :=
  #[
    spin_lockΣ;
    GFunctor (authRF (gset_disjUR gname));
    GFunctor (excl_authR gnameO);
    GFunctor (excl_authR patO);
    GFunctor (agreeR patO);
    ghost_varΣ (gmultiset tag)
  ].

Global Instance subG_mailboxΣ {Σ} : subG mailboxΣ Σ → mailboxG Σ.
Proof. solve_inG. Qed.

Definition reduce_buf (buf : list (tag * val)) : gmultiset tag :=
  list_to_set_disj (buf.*1).
Definition recv_cancel (buf : gmultiset tag)
    (Erecv : pat) (Esends : list pat) :=
  ∀ X, pat_composition_list Esends X → Erecv (buf ⊎ X).

(*
Definition pat_fold (E : gmap tag pat) : pat :=
  map_fold (λ t E c, c ⊕ (MSG t ⊙ E)) 𝟘 E.
Definition split (E : pat) (F : gmap tag pat) (freeable : bool) : Prop :=
  if freeable
    then E ≡ pat_fold F ⊕ 𝟙
    else E ≡ pat_fold F.
*) 
Definition split (E : pat) t E' (freeable : bool) : Prop :=
  if freeable then E ≡ MSG t ⊙ E' ⊕ 𝟙 else E ≡ MSG t ⊙ E'.


(* Some notations to make our life easier. *)
Notation "⌊ buf ⌋" := (reduce_buf buf).
Notation "γ ↪● X" := (own γ (● (GSet X))) (at level 40).
Notation "γ ↪◯ Y" := (own γ (◯ (GSet Y))) (at level 40).
Notation "γ ↪Ag a" := (own γ (to_agree a)) (at level 40).

Section proofs.
  Global Instance reduce_buf_perm : Proper ((≡ₚ) ==> (=)) (reduce_buf).
  Proof. induction 1; multiset_solver. Qed.
  Lemma reduce_buf_singleton_pair t v : ⌊ [(t, v)] ⌋ = {[+ t +]}.
  Proof. unfold reduce_buf. multiset_solver. Qed.
  Lemma reduce_buf_cons msg buf : ⌊ msg :: buf ⌋ = {[+ msg.1 +]} ⊎ ⌊ buf ⌋.
  Proof. unfold reduce_buf. multiset_solver. Qed.
  Lemma reduce_buf_nil_iff buf : ⌊ buf ⌋ = ∅ ↔ buf = [].
  Proof.
    split; intros H.
    - destruct buf; first done. rewrite reduce_buf_cons in H. multiset_solver.
    - by subst.
  Qed.
  Lemma reduce_buf_app buf1 buf2 : ⌊ buf1 ++ buf2 ⌋ = ⌊ buf1 ⌋ ⊎ ⌊ buf2 ⌋.
  Proof. induction buf1; multiset_solver. Qed.
  Lemma reduce_buf_delete buf n t v :
    buf !! n = Some (t, v) → ⌊ delete n buf ⌋ = ⌊ buf ⌋ ∖ {[+ t +]}.
  Proof.
    intros Hlookup. apply delete_Permutation in Hlookup. unfold reduce_buf.
    assert (list_to_set_disj buf.*1 =
      (list_to_set_disj ((t, v) :: delete n buf).*1 : gmultiset tag)) as ->.
    { by rewrite -Hlookup. }
    multiset_solver.
  Qed.
  Lemma elem_of_reduce_buf buf t v : (t, v) ∈ buf → t ∈ ⌊ buf ⌋.
  Proof. induction buf; multiset_solver. Qed.
  Lemma elem_of_reduce_buf_2 buf i t v :
    buf !! i = Some (t, v) → t ∈ ⌊ buf ⌋.
  Proof.
    intros H. apply elem_of_reduce_buf with (v := v).
    by eapply list_elem_of_lookup_2.
  Qed.
  Lemma elem_of_reduce_buf_inv buf t : t ∈ ⌊ buf ⌋ → ∃ v, (t, v) ∈ buf.
  Proof.
    induction buf as [|p buf]; simpl; intros H.
    - multiset_solver.
    - destruct (decide (t = p.1)); subst; last set_solver.
      exists p.2. rewrite -surjective_pairing. set_solver.
  Qed.
  Lemma reduce_buf_find buf t :
    is_Some (find_index (tagged t) buf) ↔ t ∈ ⌊ buf ⌋.
  Proof.
    split; intros H.
    - destruct H as (i&H). apply find_index_Some in H.
      destruct H as (p&?&Htagged&_). destruct Htagged.
      destruct p. by eapply elem_of_reduce_buf_2.
    - apply elem_of_reduce_buf_inv in H as [v H].
      eapply find_index_elem_of; done.
  Qed.

  Global Instance recv_cancel_perm :
    Proper ((=) ==> (=) ==> (≡ₚ) ==> (↔)) (recv_cancel).
  Proof.
    intros ?? -> ?? -> ?? Hperm. split; intros H ??.
    - apply H. eapply pat_equiv_forall; last done. by rewrite Hperm.
    - apply H. eapply pat_equiv_forall; last done. by rewrite -Hperm.
  Qed.
  Global Instance recv_cancel_equiv :
    Proper ((=) ==> (≡) ==> (=) ==> (↔)) (recv_cancel).
  Proof. intros ??->?????->; split; intros ???; apply H; eauto. Qed.
  Lemma recv_cancel_equiv_head buf E F Erecv Esends :
    E ≡ F → recv_cancel buf Erecv (E :: Esends) → recv_cancel buf Erecv (F :: Esends).
  Proof.
    intros Heqv H ? ?. apply H. eapply pat_equiv_forall.
    - simpl. by rewrite Heqv.
    - done.
  Qed.
  Lemma recv_cancel_empty : recv_cancel ∅ 𝟙 [].
  Proof. intros ?. multiset_solver. Qed.
  Lemma recv_cancel_singleton E : recv_cancel ∅ E [E].
  Proof.
    intros ?. simpl. intros ?. apply pat_equiv_forall with (F := E ⊙ 𝟙).
    - by rewrite pat_composition_empty_r.
    - by rewrite gmultiset_disj_union_left_id.
  Qed.
  Lemma recv_cancel_send_empty buf Erecv Esends :
    recv_cancel buf Erecv (𝟙 :: Esends) ↔ recv_cancel buf Erecv Esends.
  Proof.
    split; intros H ??; apply H; simpl.
    - eapply pat_equiv_forall; last done.
      by rewrite pat_composition_empty_l.
    - eapply pat_equiv_forall; last done; simpl.
      by rewrite pat_composition_empty_l.
  Qed.
  Lemma recv_cancel_split buf Erecv E1 E2 Esends :
    recv_cancel buf Erecv ((E1 ⊙ E2) :: Esends) →
    recv_cancel buf Erecv (E1 :: E2 :: Esends).
  Proof. intros H??. apply H. by apply pat_composition_list_split. Qed.
  Lemma recv_cancel_insert buf Erecv F Esends :
    recv_cancel buf Erecv Esends →
    recv_cancel buf (F ⊙ Erecv) (F :: Esends).
  Proof.
    intros H ? (X1 & X2 & -> & ? & HX2).
    apply H in HX2 as HE. exists X1, (buf ⊎ X2).
    multiset_solver.
  Qed.
  Lemma recv_cancel_send buf Erecv F Esends X :
    F X →
    recv_cancel buf Erecv (F :: Esends) →
    recv_cancel (buf ⊎ X) Erecv Esends.
  Proof.
    intros HF H Y HY.
    rewrite -gmultiset_disj_union_assoc. apply H.
    simpl. by exists X, Y.
  Qed.
  Lemma recv_cancel_sub_send buf Erecv E F Esends :
    E ⊑ F →
    recv_cancel buf Erecv (F :: Esends) →
    recv_cancel buf Erecv (E :: Esends).
  Proof. intros ? H ? (?&?&->&?&?). apply H. eexists _, _. auto. Qed.
  Lemma recv_cancel_sub_recv buf E F Esends :
    E ⊑ F →
    recv_cancel buf E Esends →
    recv_cancel buf F Esends.
  Proof. intros Hsub H ??. by apply Hsub, H. Qed.
End proofs.

(** Asserts that a value is a tag-value pair. *)
Definition I_msg `{!heapGS Σ} (p : tag * val) (v : val) : iProp Σ := 
  ⌜v = (#p.1, p.2)%V⌝%I.

Fixpoint ghost_send_agree `{!heapGS Σ, !mailboxG Σ}
    (γFs : gset gname) (Fs : list pat) : iProp Σ :=
  match Fs with
  | [] => ⌜γFs = ∅⌝
  | F :: Fs => ∃ γF, ⌜γF ∈ γFs⌝ ∗ γF ↪Ag F ∗ ghost_send_agree (γFs ∖ {[γF]}) Fs
  end.

Section proofs.
  Context `{!heapGS Σ, !mailboxG Σ}.
  
  Lemma tagged_prd_spec (t : nat) :
    ⊢ prd_spec I_msg (tagged t) (λ: "p", Fst "p" = #t).
  Proof.
    iIntros (x v Φ ->) "!> HΦ".
    wp_lam. wp_pures. case_bool_decide.
    - rewrite bool_decide_eq_true_2; last (by rewrite H). by iApply "HΦ".
    - rewrite bool_decide_eq_false_2; last naive_solver. by iApply "HΦ".
  Qed.

  Lemma ghost_send_agree_permutation γFs Fs1 Fs2 :
    Fs1 ≡ₚ Fs2 → ghost_send_agree γFs Fs1 ⊢ ghost_send_agree γFs Fs2.
  Proof.
    intro HFs. revert γFs. induction HFs; intros γFs; simpl; auto.
    - do 4 f_equiv. apply IHHFs.
    - iIntros "(%γF1&%&#?&%γF2&%&#?&?)". iExists γF2.
      repeat iSplit; eauto; try set_solver.
      iExists γF1. repeat iSplit.
      * iPureIntro. set_solver.
      * auto.
      * replace (γFs ∖ {[γF1]} ∖ {[γF2]}) with (γFs ∖ {[γF2]} ∖ {[γF1]})
          by set_solver; iFrame.
    - iIntros. iApply IHHFs2. iApply IHHFs1. iFrame.
  Qed.
  Global Instance ghost_send_agree_persistent γFs Fs :
    Persistent (ghost_send_agree γFs Fs).
  Proof. revert γFs. induction Fs; simpl; apply _. Qed.
  Global Instance ghost_send_agree_perm :
    Proper ((=) ==> (≡ₚ) ==> (⊣⊢)) (ghost_send_agree).
  Proof. 
    intros γFs ? <- Fs1 Fs2 HFs. iSplit; by iApply ghost_send_agree_permutation.
  Qed.
  Lemma ghost_send_agree_equiv γFs F G Fs :
    F ≡ G →
    ghost_send_agree γFs (F :: Fs) ⊢ ghost_send_agree γFs (G :: Fs).
  Proof.
    simpl. iIntros (?) "(%γF & % & #? & #?)"; simpl.
    iExists γF. iSplit; first eauto. iSplit.
    - by rewrite H.
    - done.
  Qed.
  Lemma ghost_send_agree_insert γF γFs F Fs :
    γF ∉ γFs →
    γF ↪Ag F ∗ ghost_send_agree γFs Fs ⊢
    ghost_send_agree ({[γF]} ∪ γFs) (F :: Fs).
  Proof.
    simpl. iIntros (?) "[? ?]". iExists γF. iSplit.
    - iPureIntro. set_solver.
    - iFrame. by replace (({[γF]} ∪ γFs) ∖ {[γF]}) with γFs by set_solver.
  Qed.
  Lemma ghost_send_agree_remove γF γFs F Fs :
    γF ∈ γFs →
    γF ↪Ag F ∗ ghost_send_agree γFs Fs ⊢
    ∃ Fs' G, ⌜G ≡ F ∧ Fs ≡ₚ G :: Fs'⌝ ∗ ghost_send_agree (γFs ∖ {[γF]}) Fs'.
  Proof.
    revert γFs. iInduction Fs as [|F' Fs]; iIntros (γFs HγFin) "(#HγF&#H)"; simpl.
    - iDestruct "H" as "%". set_solver.
    - iDestruct "H" as "(%γG & %HγGin & HγG & H)".
      destruct (decide (γF = γG)); simplify_eq.
      * iCombine "HγF HγG" gives %Hequiv%to_agree_op_inv. eauto.
      * iDestruct ("IHFs" with "[%] [$HγF $H]") as "HFs"; first set_solver.
        iDestruct "HFs" as (Fs' G) "[[%Hequiv %Hperm] Hagree]".
        iExists (F' :: Fs'), G. iSplit; first iPureIntro.
        + split; first done. rewrite Hperm. constructor.
        + simpl. iExists γG.
          replace (γFs ∖ {[γG]} ∖ {[γF]}) with (γFs ∖ {[γF]} ∖ {[γG]}); last first.
          { clear Hperm Hequiv. set_solver. } 
          iSplit; last eauto. clear Hperm Hequiv. iPureIntro. set_solver.
  Qed.
  Lemma elem_of_ghost_send_agree γF γFs F Fs :
    γF ∈ γFs → γF ↪Ag F ∗ ghost_send_agree γFs Fs ⊢ ⌜∃ G, F ≡ G ∧ G ∈ Fs⌝.
  Proof.
    iIntros (Hin) "[#HγF #HγFs]".
    iDestruct (ghost_send_agree_remove with "[$HγF $HγFs]")
      as "(%Fs' & %G & [% %Hperm] & ?)"; first done.
    iExists G. iPureIntro.
    rewrite Hperm. split; first done. by left.
  Qed.
End proofs.

(* Lock invariant. *)
Definition mailbox_lock_inv `{!heapGS Σ, !mailboxG Σ} (γsend γrecv : gname)
    (rc l : loc) (Φs : predTable Σ) : iProp Σ :=
  ∃ (nrc : nat) buf (Erecv : pat)
    (γEsends : gset gname) (Esends : list pat),
    (* Physical representation of [rc]. *)
    rc ↦ #nrc ∗
    (* Physical representation of [l]. *)
    llist I_msg l buf ∗
    (* Conformance of [buf]. *)
    predTable_conformance buf Φs ∗
    (* Partial ownership of the receive pattern. *)
    own γrecv (●E Erecv) ∗
    (* Authoritative ownership of the send patterns. *)
    γsend ↪● γEsends ∗ ghost_send_agree γEsends Esends ∗
    (* Reference count must be equal to number of send patterns. *)
    ⌜nrc = (length Esends + 1)%nat⌝ ∗
    (* Sends and receives must cancel eachother. *)
    ⌜recv_cancel ⌊ buf ⌋ Erecv Esends⌝ ∗
    (* The receive and send patterns must be inhabited. *)
    ⌜pat_inhabited Erecv ∧ Forall pat_inhabited Esends⌝.

(* Representation of mailboxes. *)
Definition is_mailbox `{!heapGS Σ, !mailboxG Σ} (c : capability) (b : val)
    (Φs : predTable Σ) (E : pat) : iProp Σ :=
  ∃ (l rc : loc) lk γlk γsend γrecv E',
    (* Shape of [b]. *)
    ⌜b = (#l, #rc, lk)%V⌝ ∗
    (* Lock invariant. *)
    is_lock γlk lk (mailbox_lock_inv γsend γrecv rc l Φs) ∗
    (* [E] must be inhabited. *)
    ⌜pat_inhabited E⌝ ∗
    match c with
    | Send => ∃ γE, ⌜E ⊑ E'⌝ ∗ γE ↪Ag E' ∗ γsend ↪◯ {[ γE ]}
    | Recv => ⌜E' ⊑ E⌝ ∗ own γrecv (◯E E')
    end.

Notation "b ↣ <! Φs > E" := (is_mailbox Send b Φs E)
  (at level 20, Φs at level 40, format "b  ↣  <!  Φs >  E").
Notation "b ↣ <? Φs > E" := (is_mailbox Recv b Φs E)
  (at level 20, Φs at level 40, format "b  ↣  <?  Φs >  E").

Section proof.
  Context `{!heapGS Σ, !mailboxG Σ}.

  Global Instance: Params (@is_mailbox) 5 := {}.

  Lemma mailbox_lock_inv_equiv_aux γsend γrecv rc l Φs1 Φs2 :
    Φs1 ≡ Φs2 →
    mailbox_lock_inv γsend γrecv rc l Φs1 ⊢ mailbox_lock_inv γsend γrecv rc l Φs2.
  Proof.
    iIntros (HΦs) "(%&%&%&%&%&?&?&H&?&?&?&%&%&%&%)".
    repeat iExists _. iFrame.
    repeat iSplit; eauto.
    iApply predTable_conformance_equiv; eauto.
  Qed.
  Lemma mailbox_lock_inv_equiv γsend γrecv rc l Φs1 Φs2 :
    Φs1 ≡ Φs2 →
    mailbox_lock_inv γsend γrecv rc l Φs1 ⊣⊢ mailbox_lock_inv γsend γrecv rc l Φs2.
  Proof. intros HΦs. iSplit; by iApply mailbox_lock_inv_equiv_aux. Qed.
  Lemma is_mailbox_proper_aux c b Φs1 Φs2 E1 E2 :
    Φs1 ≡ Φs2 →
    E1 ≡ E2 →
    is_mailbox c b Φs1 E1 ⊢ is_mailbox c b Φs2 E2.
  Proof.
    iIntros (HΦs HE) "Hb"; destruct c.
    - iDestruct "Hb" as "(%&%&%&%&%&%&%&->&#?&%&%&?)";
      repeat iExists _. iFrame.
      rewrite mailbox_lock_inv_equiv; last done.
      rewrite -HE; eauto.
    - iDestruct "Hb" as "(%&%&%&%&%&%&%&->&#?&%&%&#?&?)";
      repeat iExists _; iFrame.
      rewrite mailbox_lock_inv_equiv; last done.
      rewrite -HE; eauto.
  Qed.
  Global Instance is_mailbox_proper c b :
    Proper ((≡) ==> (≡) ==> (⊣⊢)) (is_mailbox c b).
  Proof.
    intros pTbl1 pTbl2 Hp E1 E2 HE. iSplit; by iApply is_mailbox_proper_aux.
  Qed.
  Global Instance is_mailbox_contractive n c b :
    Proper (dist_later n ==> eq ==> dist n) (is_mailbox c b : predTable Σ → _).
  Proof.
    solve_proper_prepare.
    do 16 f_equiv. f_contractive.
    solve_proper.
  Qed.
  Lemma send_sub E1 E2 Φs b : pat_inhabited E2 → E2 ⊑ E1 → b ↣ <! Φs>E1 ⊢ b ↣ <! Φs>E2.
  Proof.
    iIntros (Hinh H) "(%&%&%&%&%&%&%&->&#?&%&%&%&#?&?)".
    iFrame. repeat iExists _, _, _, _, _, E'. repeat iSplit; eauto.
    by rewrite H.
  Qed.
  (*
  Lemma send_sub_pred E Φs1 Φs2 b : Φs1 ⊆ Φs2 → b ↣ <! Φs2>E ⊢ b ↣ <! Φs1>E.
  Proof.
    iIntros (H) "(%&%&%&%&%&%&%&%&%&->&#?&%&?&[% %]&?)".
    iFrame. iExists _, _, _, _, _, Φs'. repeat iSplit; eauto.
    iPureIntro. by erewrite H.
  Qed.
  *)
  Lemma recv_sub E1 E2 Φs b : E1 ⊑ E2 → b ↣ <? Φs>E1 ⊢ b ↣ <? Φs>E2.
  Proof.
    iIntros (H) "(%&%&%&%&%&%&%&->&#?&%&%&?)".
    iFrame. repeat iExists _. repeat iSplit; eauto.
    - iPureIntro. by eapply pat_inhabited_sqsubseteq.
    - iPureIntro. by eapply pat_sqsubseteq_transitive.
  Qed.
  Lemma send_choice_left E1 E2 Φs b :
    pat_inhabited E1 → b ↣ <! Φs>(E1 ⊕ E2) ⊢ b ↣ <! Φs>E1.
  Proof.
    iIntros (?) "Hb".
    iApply (send_sub with "Hb"); first done.
    apply pat_choice_sub_l.
  Qed.
  Lemma send_choice_right E1 E2 Φs b :
    pat_inhabited E2 → b ↣ <! Φs>(E1 ⊕ E2) ⊢ b ↣ <! Φs>E2.
  Proof.
    iIntros (?) "Hb".
    iApply (send_sub with "Hb"); first done.
    apply pat_choice_sub_r.
  Qed.

  Lemma new_mailbox_spec Φs :
    {{{ True }}}
      new_mailbox #()
    {{{ b, RET b; b ↣ <? Φs>𝟙 }}}.
  Proof.
    iIntros (Ψ) "_ HΨ". wp_lam.
    wp_smart_apply (lnil_spec I_msg with "[//]") as (l) "Hl".
    (* Allocate the reference counter. *)
    wp_alloc rc as "Hrc".
    (* Allocate [γEsend] and [γrecv] to keep track of the receive pattern. *)
    assert (pat_inhabited 𝟙) by (apply pat_inhabited_empty).
    iMod (own_alloc (to_agree 𝟙)) as (γErecv) "#HγErecv"; first done.
    iMod (own_alloc (●E 𝟙 ⋅ ◯E 𝟙)) as (γrecv) "[Hγrecv● Hγrecv◯]".
    { by apply auth_both_valid_discrete. }
    (* Allocate [γsend] to keep track of the send patterns. *)
    iMod (own_alloc (● GSet ∅ ⋅ ◯ GSet ∅)) as (γsend) "[Hγsend● Hγsend◯]".
    { by apply auth_both_valid_discrete. }
    (* Allocate the lock invariant. *)
    wp_smart_apply (newlock_spec (mailbox_lock_inv γsend γrecv rc l Φs)
      with "[$Hl $Hrc $Hγrecv● $Hγsend●]") as (lk γlk) "Hlk".
    { iExists []. repeat iSplit; try done.
      - iApply predTable_conformance_nil.
      - iPureIntro. apply recv_cancel_empty. }
    wp_pures. iApply "HΨ". iModIntro.
    repeat iExists _. iFrame; auto.
  Qed.
  (* This lemma allows us to split a send mailbox that allows us to send both
  [E1] and [E2] into two send mailboxes that allow us to send [E1] and [E2]
  separately. *)
  Lemma clone_spec_send E1 E2 Φs b :
    {{{ b ↣ <! Φs>(E1 ⊙ E2) }}}
      clone b
    {{{ b', RET b'; b ↣ <! Φs>E1 ∗ b' ↣ <! Φs>E2 }}}.
  Proof.
    iIntros (Ψ) "Hb HΨ". wp_lam.
    iDestruct "Hb" as (? ? ? ? ? ? Esend)
      "(->&#Hlk&%Hinb&%γEsend&%&#HγEsend&Hγsend◯)".
    apply pat_inhabited_composition_iff in Hinb as [? ?].
    wp_smart_apply (acquire_spec with "Hlk") as "[Hlkd Hlkinv]".
    iDestruct "Hlkinv" as (nrc buf ? γEsends Esends)
      "(Hrc&Hl&HΦs&Hγrecv●&Hγsend●&#HγEsends&%&%Hcnl&%Hinb1&%Hinb2)".
    wp_pures. wp_load. wp_store.
    iCombine "Hγsend● Hγsend◯"
      gives %[?%gset_disj_included%elem_of_subseteq_singleton _]%auth_both_valid_discrete.
    set (γEsends' := γEsends ∖ {[ γEsend ]}).
    iMod (own_update_2 with "Hγsend● Hγsend◯") as "Hγsend●".
    { apply (auth_update_dealloc _ _ (GSet γEsends')).
      apply gset_disj_dealloc_local_update. }
    (* Alloc two new agreement variables, for [E1] and [E2]. *)
    iMod (own_alloc_cofinite (to_agree E1) γEsends')
      as (γE1send HγE1send) "#HγE1send"; first done.
    iMod (own_alloc_cofinite (to_agree E2) (γEsends' ∪ {[ γE1send ]}))
      as (γE2send [HγE2send HE1E2%not_elem_of_singleton_1]%not_elem_of_union) "#HγE2send"; first done.
    (* Add the agreement variables we just allocated to [γsend]. *)
    iMod (own_update _ _ (● _ ⋅ (◯ GSet {[ γE1send ]} ⋅ ◯ (GSet {[ γE2send ]})))
      with "Hγsend●") as "(Hγsend● & Hγsend◯1 & Hγsend◯2)".
    { rewrite -auth_frag_op gset_disj_union; last set_solver.
      apply auth_update_alloc, gset_disj_alloc_empty_local_update.
      set_solver. }
    iDestruct (ghost_send_agree_remove with "[$HγEsend $HγEsends]")
      as "(%Esends'&%Esend'&[%HEsend' %HEsends]&HγEsends')"; first done.
    (* Close the lock invariant. *)
    wp_smart_apply (release_spec with "[Hrc Hl Hγrecv● Hγsend● HγEsend HΦs $Hlk $Hlkd]") as "_".
    { iFrame. iExists (nrc + 1), (E1 :: E2 :: Esends'). repeat iSplit; auto.
      - by replace (nrc + 1%nat)%Z with (Z.of_nat (nrc + 1)) by lia.
      - replace ({[γE1send; γE2send]} ∪ γEsends')
          with ({[γE1send]} ∪ ({[γE2send]} ∪ γEsends')); last first.
        (* We need to clear first because of a bug in Iris (iris#603). *)
        { clear -HγE1send HγE2send. set_solver. }
        iApply (ghost_send_agree_insert with "[$HγE1send HγEsends]").
        (* We need to clear first because of a bug in Iris (iris#603). *)
        { clear -HγE1send HγE2send HE1E2. set_solver. }
        by iApply (ghost_send_agree_insert with "[$HγE2send HγEsends]").
      - iPureIntro. subst. rewrite HEsends. simpl. lia.
      - iPureIntro. eapply recv_cancel_split, recv_cancel_sub_send; [done|].
        apply recv_cancel_sub_send with (F := Esend').
        * apply HEsend'.
        * by rewrite -HEsends.
      - iPureIntro.
        apply Forall_cons; split; eauto.
        apply Forall_cons; split; eauto.
        eapply Forall_cons_1 with (x := Esend'). by rewrite -HEsends. }
     wp_pures. iApply "HΨ".
     iModIntro. iSplitL "Hγsend◯1".
     - iExists _, _, _, _, _, _, E1; repeat iSplit; eauto.
     - iExists _, _, _, _, _, _, E2; repeat iSplit; eauto.
  Qed.
  (* This lemma allows us to split a receive mailbox that can receive [E2] into
  a receive mailbox that can receive both [E1] and [E2], and a send mailbox that
  can send [E1]. *)
  Lemma clone_spec_recv E1 E2 Φs b :
    pat_inhabited E1 →
    {{{ b ↣ <? Φs>E2 }}}
      clone b
    {{{ b', RET b'; b ↣ <? Φs>(E1 ⊙ E2) ∗ b' ↣ <! Φs>E1 }}}.
  Proof.
    iIntros (HE1inb Ψ) "Hb HΨ". wp_lam.
    iDestruct "Hb" as (? ? ? ? ? ? Erecv1)
      "(->&#Hlk&%HE2inb&%Hsub&Hγrecv◯)".
    wp_smart_apply (acquire_spec with "Hlk") as "[Hlkd Hlkinv]".
    iDestruct "Hlkinv" as (nrc buf Erecv2 ? ?)
      "(Hrc&Hl&HΦs&Hγrecv●&Hγsend●&#HγEsends&%&%Hcnl&%Hinb1&%Hinb2)".
    wp_pures. wp_load. wp_store.
    iCombine "Hγrecv● Hγrecv◯" gives %HErecv%excl_auth_agree.
    (* Update [γrecv] to [γE1E2]. *)
    iMod (own_update_2 _ _ _ (●E (E1 ⊙ E2) ⋅ ◯E (E1 ⊙ E2)) with "Hγrecv● Hγrecv◯") as "[Hγrecv● Hγrecv◯]".
    { by apply excl_auth_update. }
    (* Allocate a new agreement variable for the send mailbox we need to create. *)
    iMod (own_alloc_cofinite (to_agree E1)) as (γE1 HγE1) "#HγE1"; first done.
    (* Add the agreement variable we just allocated to [γsend]. *)
    iMod (own_update _ _ (● _ ⋅ (◯ GSet {[ γE1 ]}))
      with "Hγsend●") as "(Hγsend● & Hγsend◯)".
    { apply auth_update_alloc, gset_disj_alloc_empty_local_update. set_solver. }
    assert (pat_inhabited (E1 ⊙ E2)).
    { by apply pat_inhabited_composition_iff. }
    (* Close the lock invariant. *)
    wp_smart_apply (release_spec with "[Hrc Hl Hγrecv● Hγsend● HΦs $Hlk $Hlkd]")
      as "_".
    { iFrame. iExists (nrc + 1), (E1 :: Esends). repeat iSplit; eauto.
      - by replace (nrc + 1%nat)%Z with (Z.of_nat (nrc + 1)) by lia.
      - iApply ghost_send_agree_insert; auto.
      - iPureIntro. simpl. lia.
      - iPureIntro. apply recv_cancel_insert.
        eapply recv_cancel_sub_recv; last done.
        by rewrite HErecv. }
    wp_pures. iApply "HΨ".
    iModIntro. iSplitL "Hγrecv◯".
    - iExists _, _, _, _, _, _, (E1 ⊙ E2); repeat iSplit; eauto.
    - iExists _, _, _, _, _, _, E1; repeat iSplit; eauto.
  Qed.
  Lemma send_spec E Φs Φ t (v : val) b :
    predTable_car Φs !! t = Some Φ →
    {{{ b ↣ <! Φs>(MSG t ⊙ E) ∗ Φ v }}}
      send b #t v
    {{{ RET #(); b ↣ <! Φs>E }}}.
  Proof.
    iIntros (HΦ Ψ) "[Hb HΦ] HΨ". wp_lam.
    iDestruct "Hb" as (? ? ? ? ? ? Esend)
      "(->&#Hlk&%Hinb&%γEsend&%&#HγEsend&Hγsend◯)".
    wp_smart_apply (acquire_spec with "Hlk") as "[Hlkd Hlkinv]".
    iDestruct "Hlkinv" as (nrc buf Erecv ? ?)
      "(Hrc&Hl&HΦs&Hγrecv●&Hγsend●&#HγEsends&%&%Hcnl&%Hinb1&%Hinb2)".
    wp_smart_apply (lpush_back_spec _ _ _ (t, v) with "[$Hl //]") as "Hl".
    iCombine "Hγsend● Hγsend◯"
      gives %[?%gset_disj_included%elem_of_subseteq_singleton _]%auth_both_valid_discrete.
    iMod (own_update_2 with "Hγsend● Hγsend◯") as "Hγsend●".
    { apply auth_update_dealloc, gset_disj_dealloc_local_update. }
    iMod (own_alloc_cofinite (to_agree E) (γEsends ∖ {[γEsend]})) as (γE HγE) "#HγE"; first done.
    assert (pat_inhabited E).
    { by apply pat_inhabited_composition_iff in Hinb as [? ?]. }
    iMod (own_update _ _ (● _ ⋅ (◯ GSet {[ γE ]}))
      with "Hγsend●") as "(Hγsend● & Hγsend◯)".
    { apply auth_update_alloc, gset_disj_alloc_empty_local_update. set_solver. }
    iDestruct (ghost_send_agree_remove with "[$HγEsend $HγEsends]")
      as "(%Esends'&%Esend'&[[%HEsend %HEsends] HγEsends'])"; first done.
    (* Close the lock invariant. *)
    wp_smart_apply (release_spec with "[Hrc Hl HγE Hγrecv● Hγsend● HγEsend HΦ HΦs $Hlk $Hlkd]")
      as "_".
    { replace (nrc - 1%nat)%Z with (Z.of_nat (nrc - 1)) by lia.
      iExists _, (buf ++ [(t, v)]). iFrame. iExists (E :: Esends').
      repeat iSplit; eauto.
      - simpl. iSplit; last done. iExists Φ. eauto.
      - by iDestruct (ghost_send_agree_insert  with "[$HγEsends' $HγE]") as "H"; first set_solver.
      - iPureIntro. subst. rewrite HEsends. simpl. lia.
      - iPureIntro. rewrite reduce_buf_app; simpl.
        eapply recv_cancel_send with (F := MSG t).
        * by erewrite reduce_buf_singleton_pair.
        * rewrite Permutation_swap. apply recv_cancel_split. 
          apply recv_cancel_sub_send with (F := Esend).
          { by rewrite pat_composition_comm. }
          apply recv_cancel_sub_send with (F := Esend').
          { apply HEsend. }
          by rewrite -HEsends.
      - iPureIntro. apply Forall_cons. split; first done.
        eapply Forall_cons_1 with (x := Esend'). by rewrite -HEsends. }
    iApply "HΨ". repeat iExists _. repeat iSplit; eauto.
  Qed.
  Lemma done_spec Φs b :
    {{{ b ↣ <! Φs>𝟙 }}}
      done b
    {{{ RET #(); True }}}.
  Proof.
    iIntros (Ψ) "Hb HΨ". wp_lam.
    iDestruct "Hb" as (? ? ? ? ? ? Esend)
      "(->&#Hlk&%Hinb&%γEsend&%&#HγEsend&Hγsend◯)".
    wp_smart_apply (acquire_spec with "Hlk") as "[Hlkd Hlkinv]".
    iDestruct "Hlkinv" as (nrc buf Erecv ? ?)
      "(Hrc&Hl&HΦs&Hγrecv●&Hγsend●&#HγEsends&%&%Hcnl&%Hinb1&%Hinb2)".
    wp_pures. wp_load. wp_store.
    iCombine "Hγsend● Hγsend◯"
      gives %[Helem%gset_disj_included%elem_of_subseteq_singleton _]%auth_both_valid_discrete.
    iMod (own_update_2 with "Hγsend● Hγsend◯") as "Hγsend●".
    { apply auth_update_dealloc, gset_disj_dealloc_local_update. }
    iDestruct (ghost_send_agree_remove with "[$HγEsend $HγEsends]")
      as "(%Esends'&%Esend'&[[%HEsend %HEsends] HγEsends'])"; first done.
    assert (nrc > 0).
    { subst. rewrite HEsends. simpl. lia. }
    wp_smart_apply (release_spec with "[Hrc Hl Hγrecv● Hγsend● HγEsend HΦs $Hlk $Hlkd]")
      as "_".
    { replace (nrc - 1%nat)%Z with (Z.of_nat (nrc - 1)) by lia.
      repeat iExists _. iFrame. repeat iSplit; eauto.
      - iPureIntro. subst. rewrite HEsends. simpl. lia.
      - iPureIntro. apply recv_cancel_send_empty.
        eapply recv_cancel_sub_send; first done.
        eapply recv_cancel_equiv_head; first done.
        by rewrite -HEsends.
      - iPureIntro. eapply Forall_cons_1 with (x := Esend').
        by rewrite -HEsends. }
    by iApply "HΨ".
  Qed.
Lemma try_recv_spec E' has_freed Φ E t Φs b :
    predTable_car Φs !! t = Some Φ →
    {{{ b ↣ <? Φs>E ∗ ⌜split E t E' has_freed⌝ }}}
      try_recv b #t
    {{{ o, RET o;
          ⌜o = NONEV⌝ ∗ b ↣ <? Φs>E
        ∨ ⌜o = SOMEV NONEV ∧ has_freed⌝
        ∨ b ↣ <? Φs>E' ∗ ∃ v, ⌜o = SOMEV (SOMEV v)⌝ ∗ Φ v }}}.
  Proof.
    iIntros (HΦ Ψ) "[Hb %Hsplit] HΨ". wp_lam.
    iDestruct "Hb" as (? ? ? ? ? ? Erecv1)
      "(->&#Hlk&%HE2inb&%Hsub&Hγrecv◯)".
    wp_smart_apply (acquire_spec with "Hlk") as "[Hlkd Hlkinv]".
    iDestruct "Hlkinv" as (nrc buf Erecv2 ? ?)
      "(Hrc&Hl&HΦs&Hγrecv●&Hγsend●&#HγEsends&%&%Hcnl&%Hinb1&%Hinb2)".
    iCombine "Hγrecv● Hγrecv◯" gives %HErecv%excl_auth_agree.
    wp_smart_apply (lfind_and_remove_first_spec with "[] [$Hl]")
      as (o) "[[[-> %] Hl]|(%v&%msg&%i&(->&%Hfind&%Hlookup)&Hmsg&Hl)]";
      first (iApply tagged_prd_spec); [wp_load|]; wp_pures; [case_bool_decide as Hnrc|].
    (* [SOMEV NONEV] case: The reference count is one, and there is no matching
    message in the mailbox. *)
    - wp_smart_apply (release_spec with "[Hrc Hl Hγrecv● Hγsend● HΦs $Hlk $Hlkd]")
        as "_".
      { iFrame. iExists _. repeat iSplit; eauto. }
      wp_pures. iApply "HΨ"; iRight; iLeft.
      iPureIntro. split; first done.
      destruct has_freed; first done. simpl in Hsplit.
      rewrite Hsplit in Hsub. inversion Hnrc; subst.
      assert (length Esends = 0) by lia.
      assert (Esends = []) by (by apply nil_length_inv); subst.
      unfold recv_cancel in Hcnl.
      assert (pat_composition_list [] ∅) as Hcomp by done.
      specialize (Hcnl ∅ Hcomp).
      rewrite -HErecv in Hsub. apply Hsub in Hcnl.
      destruct Hcnl as (X1&X2&Hbuf&HX1&_).
      rewrite gmultiset_disj_union_right_id in Hbuf.
      rewrite HX1 gmultiset_disj_union_comm in Hbuf.
      assert (t ∈ ⌊ buf ⌋) as [? ?]%reduce_buf_find by multiset_solver.
      naive_solver.
    (* [NONEV] case: There is no matching message in the mailbox, but there may
    be one in the future. *)
    - subst. wp_smart_apply (release_spec with "[Hrc Hl Hγrecv● Hγsend● HΦs $Hlk $Hlkd]")
        as "_".
      { iFrame. iExists _. repeat iSplit; eauto. }
      wp_pures. iApply "HΨ"; iLeft.
      iSplitR; first done.
      iModIntro. repeat iExists _, _, _, _, _, _, Erecv1; repeat iSplit; eauto.
    (* [SOMEV (SOMEV v)] case: There is a matching message [(t, v)] in the
    mailbox. *)
    - iDestruct "Hmsg" as %->.
      iMod (own_update_2 _ _ _ (●E E' ⋅ ◯E E') with "Hγrecv● Hγrecv◯") as "[Hγrecv● Hγrecv◯]".
      { by apply excl_auth_update. }
      rewrite (predTable_conformance_delete _ _ _ _ Φ); try set_solver.
      iDestruct "HΦs" as "[HΦs HΦ]".
      destruct msg as [t' v']. replace t' with t in *; last first.
      { apply find_index_Some in Hfind as (?&?&<-&_). set_solver. }
      wp_smart_apply (release_spec with "[Hrc Hl Hγrecv● Hγsend● HΦs $Hlk $Hlkd]")
        as "_".
      { iFrame. iExists _. unfold split in Hsplit.
        destruct has_freed; repeat iSplit; eauto; subst; iPureIntro.
        - rewrite HErecv in Hcnl. intros X HX.
          specialize (Hcnl X HX). rewrite Hsplit in Hsub.
          specialize (Hsub (⌊ buf ⌋ ⊎ X) Hcnl).
          destruct Hsub as [H|H].
          * destruct H as (X1 & X2 & Heq & -> & ?).
            erewrite reduce_buf_delete; last done.
            apply list_elem_of_lookup_2, elem_of_reduce_buf in Hlookup.
            assert (⌊ buf ⌋ ∖ {[+ t +]} ⊎ X = (({[+ t +]} ⊎ X2) ∖ {[+ t +]}))
              as -> by multiset_solver.
            by assert (({[+ t +]} ⊎ X2) ∖ {[+ t +]} = X2)
              as -> by multiset_solver.
          * apply elem_of_reduce_buf_2 in Hlookup. multiset_solver.
        - destruct Hinb1 as [X HX]. rewrite HErecv in Hcnl.
          eapply recv_cancel_sub_recv in Hcnl; last done.
          apply pat_inhabited_composition_list in Hinb2 as [X' HX'].
          rewrite Hsplit in Hcnl.
          specialize (Hcnl X' HX') as [H|H]. 
          * assert (pat_inhabited ((MSG t) ⊙ E'))
              as [? ?]%pat_inhabited_composition_iff; last done.
            by exists (⌊ buf ⌋ ⊎ X').
          * assert (⌊ buf ⌋ = ∅) as Hempty by multiset_solver.
            apply reduce_buf_nil_iff in Hempty. set_solver.
        - rewrite HErecv in Hcnl. intros X HX. rewrite Hsplit in Hsub.
          specialize (Hcnl X HX). specialize (Hsub (⌊ buf ⌋ ⊎ X) Hcnl).
          destruct Hsub as (X1 & X2 & Heq & -> & ?).
          erewrite reduce_buf_delete; last done.
          apply list_elem_of_lookup_2, elem_of_reduce_buf in Hlookup.
          assert (⌊ buf ⌋ ∖ {[+ t +]} ⊎ X = (({[+ t +]} ⊎ X2) ∖ {[+ t +]}))
            as -> by multiset_solver.
          by assert (({[+ t +]} ⊎ X2) ∖ {[+ t +]} = X2)
            as -> by multiset_solver.
        - rewrite HErecv in Hinb1.
          eapply pat_inhabited_composition_iff.
          rewrite Hsplit in Hsub.
          by eapply pat_inhabited_sqsubseteq. }
      wp_pures. iApply "HΨ"; iRight; iRight.
      iModIntro. iSplitR "HΦ"; last eauto.
      repeat iExists _. iFrame. repeat iSplit; eauto.
      * iPureIntro.
        rewrite -HErecv in Hsub.
        destruct has_freed; unfold split in Hsplit; subst; last first.
        { eapply pat_inhabited_composition_iff. rewrite Hsplit in Hsub.
          by eapply pat_inhabited_sqsubseteq. }
        destruct Hinb1 as [X HX].
        eapply recv_cancel_sub_recv in Hcnl; last done.
        rewrite Hsplit in Hcnl.
        apply pat_inhabited_composition_list in Hinb2 as [X' HX'].
        specialize (Hcnl X' HX') as [?|?]. 
        + assert (pat_inhabited ((MSG t) ⊙ E'))
            as [? ?]%pat_inhabited_composition_iff; last done.
          by exists (⌊ buf ⌋ ⊎ X').
        + assert (⌊ buf ⌋ = ∅) as Hempty by multiset_solver.
          apply reduce_buf_nil_iff in Hempty. set_solver.
      * replace msg.1 with t; first set_solver.
        apply find_index_Some in Hfind as (?&Hlookup2&Htagged&_).
        rewrite Hlookup2 in Hlookup. by inv Hlookup.
  Qed.
  Lemma recv_spec E' has_freed Φ E t Φs b :
    predTable_car Φs !! t = Some Φ →
    {{{ b ↣ <? Φs>E ∗ ⌜split E t E' has_freed⌝ }}}
      recv b #t
    {{{ o, RET o;
          ⌜o = NONEV ∧ has_freed⌝
        ∨ b ↣ <? Φs>E' ∗ ∃ v, ⌜o = SOMEV v⌝ ∗ Φ v }}}.
  Proof.
    iIntros (HΦ Ψ) "[Hb %] HΨ". iLöb as "IH". wp_lam.
    wp_smart_apply (try_recv_spec with "[$Hb]")
      as (o) "[[-> Hb]|[[-> %]|[Hb (%&->&?)]]]"; eauto; wp_pures.
    (* [NONEV] case: Continue busy-loop. *)
    - iApply ("IH" with "Hb"). iApply "HΨ".
    (* [SOMEV NONEV] case: Terminate with [NONEV] to inform that there are no
       more senders. *)
    - iApply "HΨ". by iLeft.
    (* [SOMEV (SOMEV v)] case: Terminate with [SOMEV v]. *)
    - iApply "HΨ". iRight. by iFrame.
  Qed.
End proof.
