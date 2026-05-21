From iris.heap_lang Require Import proofmode notation.
From iris.bi Require Import big_op.

From zanaris.mailbox Require Import tag.
From zanaris.utils.logic Require Import gmultiset.

Definition pat := gmultiset tag → Prop.

Section definitions.
  Implicit Types (E F : pat).

  (** Includes no valid configurations. *)
  Definition pat_false : pat := λ _, False.

  (** Includes only the empty configuration. *)
  Definition pat_empty : pat := λ X, X = ∅.

  (** Includes the singleton configuration [t]. *)
  Definition pat_msg t : pat := λ X, X = {[+ t +]}.

  (** Includes any configuration that satisfies either [E] or [F]. *)
  Definition pat_choice E F : pat := λ X, E X ∨ F X.

  (** Includes any configuration that satisfies any of the patterns in [l]. *)
  Definition pat_choice_list (l : list pat) := foldr pat_choice pat_false l.

  (** Includes any configuration that can be split up into two parts [Y1] and
  [Y2], such [Y1] is a valid configuration for [E] and [Y2] is a valid
  configuration for [F]. *)
  Definition pat_composition E F : pat := λ X, ∃ Y1 Y2, X = Y1 ⊎ Y2 ∧ E Y1 ∧ F Y2.
  
  (** Includes any configuration that satisfies the composition of the patterns in [l]. *)
  Definition pat_composition_list (l : list pat) := foldr pat_composition pat_empty l.

  (** Includes any configuration that can be split up into [n] parts
  [Y₀, ..., Yₙ], such that for all [i < n], [Yᵢ] is a valid configuration for
  [E]. *)
  Definition pat_recursion E : pat := λ X, ∃ l, X = ⋃+ l ∧ Forall E l.

  (** Let [E] be a subpattern of [F] if all valid configurations for [E] are
  also a valid configurations for [F]. *)
  Global Instance pat_sqsubseteq : SqSubsetEq pat := λ E F, ∀ X, E X → F X.
  (** Let [E] and [F] be equal if [E ⊑ F] and [F ⊑ E]. *)
  Global Instance pat_equiv : Equiv pat := λ E F, E ⊑ F ∧ F ⊑ E.
  (** Whether the pattern [E] contains a tag [t]. *)
  Global Instance pat_elem_of : ElemOf tag pat := λ t E, ∃ X, E X ∧ t ∈ X.

  Definition pat_inhabited E : Prop := ∃ X, E X.
End definitions.

Notation "'MSG' t" := (pat_msg t%I)
  (at level 200, t at level 20).
Notation "𝟘" := pat_false.
Notation "𝟙" := pat_empty.
Infix "⊕" := pat_choice (at level 50, left associativity).
Notation "(⊕)" := pat_choice (only parsing).
Infix "⊙" := pat_composition (at level 40, left associativity).
Notation "(⊙)" := pat_composition (only parsing).
Notation "★ E" := (pat_recursion E) (at level 30).

Section basic_lemmas.
  Implicit Types (E F G : pat).

  Global Instance pat_equiv_equivalence : Equivalence (≡@{pat}).
  Proof.
    split.
    - split; unfold sqsubseteq, pat_sqsubseteq; by intros.
    - intros ?? Heqv. split; apply Heqv.
    - unfold equiv, pat_equiv, sqsubseteq, pat_sqsubseteq.
      intros E F G [HEF HFE] [HFG HGF]. split.
      * intros ? ?. apply HFG. by apply HEF.
      * intros ? ?. apply HFE. by apply HGF.
  Qed.
  Global Instance pat_choice_comm : Comm (≡@{pat}) (⊕).
  Proof.
    unfold Comm, pat_choice, equiv, pat_equiv, sqsubseteq, pat_sqsubseteq.
    intros x y. split; intros ? [?|?]; naive_solver.
  Qed.
  Global Instance pat_composition_comm : Comm (≡@{pat}) (⊙).
  Proof.
    unfold Comm, pat_composition, equiv, pat_equiv, sqsubseteq, pat_sqsubseteq.
    intros E F. split; intros ? (Y1&Y2&->&?&?); exists Y2, Y1; multiset_solver.
  Qed.
  Global Instance pat_choice_assoc : Assoc (≡@{pat}) (⊕).
  Proof.
    intros E F G. unfold "⊕"; split.
    - intros ? [?|[?|?]]; naive_solver.
    - intros ? [[?|?]|?]; naive_solver.
  Qed.
  Global Instance pat_composition_assoc : Assoc (≡@{pat}) (⊙).
  Proof.
    intros E F G. unfold "⊙"; split; intros ?.
    - intros (Y1&Y2&->&?&(Y3&Y4&->&?&?)). exists (Y1 ⊎ Y3), Y4. multiset_solver.
    - intros (Y1&Y2&->&(Y3&Y4&->&?&?)&?). exists Y3, (Y2 ⊎ Y4); split_and!.
      * multiset_solver.
      * done.
      * exists Y4, Y2. multiset_solver.
  Qed.
  Global Instance pat_choice_left_id : LeftId (≡@{pat}) 𝟘 (⊕).
  Proof.
    split.
    - intros ? [?|?]; done.
    - intros ??; right; done.
  Qed.
  Global Instance pat_choice_right_id : RightId (≡@{pat}) 𝟘 (⊕).
  Proof. intros X. rewrite pat_choice_comm. apply pat_choice_left_id. Qed.
  Global Instance pat_composition_left_id : LeftId (≡@{pat}) 𝟙 (⊙).
  Proof.
    split; intros ?.
    - intros (?&?&->&->&?). by rewrite gmultiset_disj_union_left_id.
    - intros ?. exists ∅, X. by rewrite gmultiset_disj_union_left_id.
  Qed.
  Global Instance pat_composition_right_id : RightId (≡@{pat}) 𝟙 (⊙).
  Proof. intros X. rewrite pat_composition_comm. apply pat_composition_left_id. Qed.
  Global Instance pat_composition_left_absorb : LeftAbsorb (≡@{pat}) 𝟘 (⊙).
  Proof.
    intros E; split.
    - by intros ? (?&?&?&?&?).
    - by intros ??.
  Qed.
  Global Instance pat_composition_right_absorb : RightAbsorb (≡@{pat}) 𝟘 (⊙).
  Proof. intros E. rewrite pat_composition_comm. apply pat_composition_left_absorb. Qed. 
  Global Instance pat_sqsubseteq_reflexive : Reflexive (⊑@{pat}).
  Proof. by intros ???. Qed.
  Global Instance pat_sqsubseteq_transitive : Transitive (⊑@{pat}).
  Proof. intros ???????. naive_solver. Qed.

  Global Instance pat_sqsubseteq_proper :
    Proper ((≡) ==> (≡) ==> iff) (⊑@{pat}).
  Proof.
    intros ??[??]??[??]. split; intros ???; naive_solver.
  Qed.
  Global Instance pat_choice_proper :
    Proper ((≡) ==> (≡) ==> (≡)) pat_choice.
  Proof.
    intros ??[??]??[??]. split; intros ? [?|?].
    - left; naive_solver.
    - right; naive_solver.
    - left; naive_solver.
    - right; naive_solver.
  Qed.
  Global Instance pat_composition_proper :
    Proper ((≡) ==> (≡) ==> (≡)) pat_composition.
  Proof.
    intros E1 E2 [HE1 HE2] G1 G2 [HG1 HG2]. split;
      intros E (Y1&Y2&->&HE&HG); exists Y1, Y2; naive_solver.
  Qed.
  Global Instance pat_recursion_proper :
    Proper ((≡) ==> (≡)) pat_recursion.
  Proof.
    intros E1 E2 [Hsub1 Hsub2]. split; intros ? (l&->&Hl);
      exists l; split; induction l as [|x l]; eauto;
      apply Forall_cons_1 in Hl as [HE1 Hl]; apply Forall_cons_2; naive_solver.
  Qed.
  Global Instance pat_inhabited_proper :
    Proper ((≡) ==> (↔)) pat_inhabited.
  Proof.
    intros E1 E2 [Hsub1 Hsub2]. split; intros [X H]; exists X.
    - by apply Hsub1.
    - by apply Hsub2.
  Qed.
  Global Instance pat_choice_list_perm :
    Proper ((≡ₚ) ==> (≡)) pat_choice_list.
  Proof.
    induction 1; simpl.
    - done.
    - by rewrite IHPermutation.
    - assert (x ⊕ y ≡ y ⊕ x) as H by (apply pat_choice_comm).
      by rewrite pat_choice_assoc -H pat_choice_assoc.
    - by rewrite IHPermutation1 IHPermutation2.
  Qed.
  Global Instance pat_composition_list_perm :
    Proper ((≡ₚ) ==> (≡)) pat_composition_list.
  Proof.
    induction 1; simpl.
    - done.
    - by rewrite IHPermutation.
    - assert (x ⊙ y ≡ y ⊙ x) as H by (apply pat_composition_comm).
      by rewrite pat_composition_assoc -H pat_composition_assoc.
    - by rewrite IHPermutation1 IHPermutation2.
  Qed.
  
  Lemma pat_equiv_forall E F : E ≡ F → ∀ X, E X ↔ F X.
  Proof. unfold equiv, pat_equiv. naive_solver. Qed.
End basic_lemmas.

Canonical patO := discreteO pat.

Section pat_composition_list_lemmas.
  Implicit Types (E F : pat).
  
  Lemma pat_composition_list_split E1 E2 Es :
    pat_composition_list (E1 ⊙ E2 :: Es) ≡ pat_composition_list (E1 :: E2 :: Es).
  Proof.
    unfold pat_composition_list; simpl. split; by apply pat_composition_assoc.
  Qed.
End pat_composition_list_lemmas.

Section pat_false_lemmas.
  Implicit Types (E : pat).

  Lemma pat_false_sqsubseteq E : 𝟘 ⊑ E.
  Proof. by intros ??. Qed.
End pat_false_lemmas.

Section pat_empty_lemmas.
  Lemma pat_empty_iff X : 𝟙 X ↔ X = ∅.
  Proof. done. Qed.
End pat_empty_lemmas.

Section pat_choice_lemmas.
  Implicit Types (E F : pat).

  Lemma pat_choice_comm_equiv E F : E ⊕ F ≡ F ⊕ E.
  Proof. apply pat_choice_comm. Qed.
  Lemma pat_choice_assoc_equiv E F G : E ⊕ (F ⊕ G) ≡ (E ⊕ F) ⊕ G.
  Proof. apply pat_choice_assoc. Qed.
  Lemma pat_choice_false_l E : 𝟘 ⊕ E ≡ E.
  Proof. apply pat_choice_left_id. Qed.
  Lemma pat_choice_false_r E : E ⊕ 𝟘 ≡ E.
  Proof. apply pat_choice_right_id. Qed.
  Lemma pat_choice_sub_l E F : E ⊑ E ⊕ F.
  Proof. intros ??. by left. Qed.
  Lemma pat_choice_sub_r E F : F ⊑ E ⊕ F.
  Proof. intros ??. by right. Qed.
  Lemma pat_choice_sub_l_2 E F G : E ⊕ F ⊑ G → E ⊑ G.
  Proof. intros H ??. apply H. by left. Qed.
  Lemma pat_choice_sub_r_2 E F G : E ⊕ F ⊑ G → F ⊑ G.
  Proof. intros H ??. apply H. by right. Qed.
  Lemma pat_choice_sub_inv E F G : E ⊑ G → F ⊑ G → E ⊕ F ⊑ G.
  Proof. intros ??? [H|H]; naive_solver. Qed.
End pat_choice_lemmas.

Section pat_composition_lemmas.
  Implicit Types (E F G : pat).

  Lemma pat_composition_comm_equiv E F : E ⊙ F ≡ F ⊙ E.
  Proof. apply pat_composition_comm. Qed.
  Lemma pat_composition_assoc_equiv E F G : E ⊙ (F ⊙ G) ≡ (E ⊙ F) ⊙ G.
  Proof. apply pat_composition_assoc. Qed.
  Lemma pat_composition_empty_l E : 𝟙 ⊙ E ≡ E.
  Proof. apply pat_composition_left_id. Qed.
  Lemma pat_composition_empty_r E : E ⊙ 𝟙 ≡ E.
  Proof. apply pat_composition_right_id. Qed.
  Lemma pat_composition_false_l E : 𝟘 ⊙ E ≡ 𝟘.
  Proof. apply pat_composition_left_absorb. Qed.
  Lemma pat_composition_false_r E : E ⊙ 𝟘 ≡ 𝟘.
  Proof. apply pat_composition_right_absorb. Qed.
  Lemma pat_composition_sub_mono E1 E2 F1 F2:
    E1 ⊑ E2 → F1 ⊑ F2 → E1 ⊙ F1 ⊑ E2 ⊙ F2.
  Proof.
    intros H1 H2. intros X (Y1&Y2&->&HE1&HF1).
    exists Y1, Y2. set_solver.
  Qed.
End pat_composition_lemmas.

Section pat_recursion_lemmas.
  Implicit Types (E : pat).

  Lemma pat_recursion_empty_sqsubseteq E : 𝟙 ⊑ ★E.
  Proof. intros ??. exists []. multiset_solver. Qed.
  Lemma pat_recursion_refl_sqsubseteq E : E ⊑ ★E.
  Proof. intros X ?. exists [X]. multiset_solver. Qed.
  Lemma pat_recursion_composition_sqsubseteq E : E ⊙ ★E ⊑ ★E.
  Proof. intros X (X1&?&->&?&Xs&->&?). exists (X1::Xs). multiset_solver. Qed.
  Lemma pat_recursion_equiv E : ★E ≡ E ⊙ ★E ⊕ 𝟙.
  Proof.
    split.
    - intros ? (l&->&Hl). destruct l as [|x l]; simpl; [by right|left].
      apply Forall_cons_1 in Hl as [HE1 Hl]. exists x, (⋃+ l).
      unfold pat_recursion; naive_solver.
    - intros ? [(Y1&Y2&->&HY1&l&->&Hl)|?];
        [exists (Y1::l)|exists []]; naive_solver.
  Qed.
  Lemma pat_recursion_composition_twice E : ★E ≡ ★E ⊙ ★E.
  Proof.
    split; intros X HX.
    - exists ∅, X. split; first multiset_solver. split; last done.
      by apply pat_recursion_empty_sqsubseteq.
    - destruct HX as (X1&X2&->&HX1&HX2).
      destruct HX1 as (Xs1&->&HXs1).
      destruct HX2 as (Xs2&->&HXs2).
      exists (Xs1 ++ Xs2). split.
      * by rewrite gmultiset_disj_union_list_app.
      * by apply Forall_app.
  Qed.
  Lemma pat_recursion_sub_mono E F : E ⊑ F → ★E ⊑ ★F.
  Proof.
    intros Hsub ? H. destruct H as [l [-> H]].
    exists l. split; first done.
    induction l; first done. 
    apply Forall_cons in H as [? ?].
    apply Forall_cons_2; naive_solver.
  Qed.
End pat_recursion_lemmas.

Section pat_inhabited_lemmas.
  Lemma pat_inhabited_empty : pat_inhabited 𝟙.
  Proof. by exists ∅. Qed.
  Lemma pat_inhabited_msg t : pat_inhabited (MSG t).
  Proof. by exists {[+ t +]}. Qed.
  Lemma pat_inhabited_composition_iff E1 E2 :
    pat_inhabited (E1 ⊙ E2) ↔ pat_inhabited E1 ∧ pat_inhabited E2.
  Proof.
    split; intros H.
    - destruct H as [? (X1&X2&->&HX1&HX2)]. split; by eexists.
    - destruct H as [[X1 ?] [X2 ?]]. exists (X1 ⊎ X2). by exists X1, X2.
  Qed.
  Lemma pat_inhabited_choice_iff E1 E2 :
    pat_inhabited (E1 ⊕ E2) ↔ pat_inhabited E1 ∨ pat_inhabited E2.
  Proof.
    split; intros H.
    - destruct H as [X [H|H]]; [left|right]; by eexists.
    - destruct H as [[X H]|[X H]]; exists X; by [left|right].
  Qed.
  Lemma pat_inhabited_composition_list Es :
    pat_inhabited (pat_composition_list Es) ↔ Forall pat_inhabited Es.
  Proof.
    induction Es; simpl.
    - split; first done. intros. apply pat_inhabited_empty.
    - split; rewrite pat_inhabited_composition_iff; intros H.
      * apply Forall_cons_2; last apply IHEs; naive_solver.
      * apply Forall_cons_1 in H. split; first naive_solver.
        apply IHEs; naive_solver.
  Qed.
  Lemma pat_inhabited_choice_list Es :
    pat_inhabited (pat_choice_list Es) ↔ Exists pat_inhabited Es.
  Proof.
    induction Es; simpl.
    - split; by [intros [? ?]|rewrite Exists_nil].
    - split; rewrite pat_inhabited_choice_iff; intros H.
      * apply Exists_cons. naive_solver.
      * apply Exists_cons in H. destruct H as [H|H]; first (by left).
        right. by apply IHEs.
  Qed.
  Lemma pat_inhabited_recursion E : pat_inhabited (★E).
  Proof.
    rewrite pat_recursion_equiv.
    apply pat_inhabited_choice_iff; right.
    apply pat_inhabited_empty.
  Qed.
  Lemma pat_inhabited_sqsubseteq E1 E2 :
    E1 ⊑ E2 → pat_inhabited E1 → pat_inhabited E2.
  Proof. intros ? [X HX]. exists X. by apply H. Qed.
End pat_inhabited_lemmas.
