From iris.heap_lang Require Import proofmode notation.
From iris.algebra Require Import gmap.

From zanaris.mailbox Require Export tag.

Record predTable Σ := PredTable {
  predTable_car : gmap nat (val → iProp Σ)
}.
Arguments PredTable {_}.
Arguments predTable_car {_}.

Section predTable_cofe.
  Context {Σ : gFunctors}.

  Instance predTable_equiv : Equiv (predTable Σ) := λ Φs1 Φs2,
    predTable_car Φs1 ≡@{gmap nat (val -d> iProp Σ)} predTable_car Φs2.
  Instance predTable_dist : Dist (predTable Σ) := λ n Φs1 Φs2,
    predTable_car Φs1 ≡{n}@{gmap nat (val -d> iProp Σ)}≡ predTable_car Φs2.
  Lemma predTable_ofe_mixin : OfeMixin (predTable Σ).
  Proof. by apply (iso_ofe_mixin (predTable_car : _ → gmap nat (val -d> iProp Σ))). Qed.
  Canonical Structure predTableO := Ofe (predTable Σ) predTable_ofe_mixin.
  Global Instance predTable_cofe : Cofe predTableO.
  Proof.
    apply (iso_cofe (PredTable : gmap nat (val -d> iProp Σ) → _)
      (predTable_car : _ → gmap nat (val -d> iProp Σ)))=> //.
  Qed.
  Global Instance predTable_inhabited : Inhabited (predTable Σ) :=
    populate (PredTable ∅).
    
  Lemma predTable_equivI `{!Sbi PROP} Φs1 Φs2 :
    Φs1 ≡ Φs2 ⊣⊢@{PROP} ∀ k, predTable_car Φs1 !! k ≡@{option (val -d> iProp Σ)} predTable_car Φs2 !! k.
  Proof. by sbi_unfold. Qed.
  
  Global Instance predTable_ne : NonExpansive (PredTable : gmap nat (val -d> iProp Σ) → predTable Σ).
  Proof. solve_proper_prepare. naive_solver. Qed.
End predTable_cofe.

Section definitions.
  Context {Σ : gFunctors}.

  Implicit Types (Φs : predTable Σ).

  (** Asserts that all messages in [msgs] conform to [predTbl]. *)
  Definition predTable_conformance (msgs : list (tag * val)) (Φs : predTable Σ) : iProp Σ :=
    [∗ list] msg ∈ msgs, ∃ Φ, ⌜(predTable_car Φs !! msg.1) = Some Φ⌝ ∗ Φ msg.2.

  Lemma predTable_conformance_equiv Φs1 Φs2 msgs :
    Φs1 ≡ Φs2 ∗ predTable_conformance msgs Φs1 ⊢ predTable_conformance msgs Φs2.
  Proof.
    iIntros "[#HΦs H]". unfold predTable_conformance.
    iApply (big_sepL_impl with "H").
    iIntros "!>" (k [t v] Hk) "/= (%Φ & %Ht & HΦ)".
    rewrite predTable_equivI.
    iSpecialize ("HΦs" $! t). rewrite option_equivI Ht.
    destruct (predTable_car Φs2 !! _) as [Φ'|] eqn:Ht'; last done.
    iExists Φ'. iSplit; first done.
    rewrite discrete_fun_equivI. by iRewrite -("HΦs" $! v).
  Qed.
  Global Instance predTable_conformance_ne msgs : NonExpansive (predTable_conformance msgs).
  Proof. 
    apply (ne_internal_eq (PROP := iProp Σ)).
    iIntros (? ?) "#Hequiv".
    iApply prop_ext. iModIntro. iSplit; iIntros "H";
      iApply predTable_conformance_equiv; eauto.
    iSplitR.
    - rewrite internal_eq_sym. iApply "Hequiv".
    - done.
  Qed.
End definitions.

Section proofs.
  Context {Σ : gFunctors}.

  Implicit Types (predTbl : predTable Σ).

  Lemma predTable_conformance_nil predTbl : ⊢ predTable_conformance [] predTbl.
  Proof. by unfold predTable_conformance. Qed.
  
  Lemma predTable_conformance_singleton predTbl msg Φ :
    ⌜predTable_car predTbl !! msg.1 = Some Φ⌝ ∗ Φ msg.2 ⊢ predTable_conformance [msg] predTbl.
  Proof. iIntros "HΦ". unfold predTable_conformance. by iFrame. Qed.
  
  Lemma predTable_conformance_app predTbl msgs1 msgs2 :
    predTable_conformance msgs1 predTbl ∗ predTable_conformance msgs2 predTbl ⊢
    predTable_conformance (msgs1 ++ msgs2) predTbl.
  Proof.
    iIntros "[HT1 HT2]". unfold predTable_conformance.
    rewrite big_sepL_app. iFrame.
  Qed.

  (** Shows that we can remove an element from [msgs], and then gain ownership
  over the resources asserted by [predTbl] for that element. *)
  Lemma predTable_conformance_delete predTbl msgs n msg Φ :
    msgs !! n = Some msg →
    predTable_car predTbl !! msg.1 = Some Φ →
    predTable_conformance msgs predTbl ⊢ predTable_conformance (delete n msgs) predTbl ∗ Φ msg.2.
  Proof.
    intros Hmsgs HΦ. iIntros "HT".
    iAssert (⌜predTable_conformance msgs predTbl = predTable_conformance (take n msgs ++ msg :: drop (S n) msgs) predTbl⌝)%I
      with "[HT]" as "->".
    { apply take_drop_middle in Hmsgs. by rewrite Hmsgs. }
    unfold predTable_conformance. rewrite delete_take_drop big_sepL_app.
    iDestruct "HT" as "(HT1 & Hv & HT2)".
    iSplitR "Hv"; [iFrame|]. iDestruct "Hv" as (Φ') "[%Hlookup H]".
    replace Φ with Φ' by set_solver. iFrame.
  Qed.
End proofs.
