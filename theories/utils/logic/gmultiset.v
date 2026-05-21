From stdpp Require Import gmultiset.

Section more_lemmas.
  Context `{Countable A}.
  Implicit Types X Y : gmultiset A.

  Lemma gmultiset_disj_union_singleton X1 X2 Y x :
    X1 ⊎ X2 = Y ⊎ {[+ x +]} →
    (∃ X', X1 = X' ⊎ {[+ x +]} ∧ Y = X' ⊎ X2)
      ∨
    (∃ X', X2 = X' ⊎ {[+ x +]} ∧ Y = X1 ⊎ X').
  Proof.
    intros Heq. assert (x ∈ X1 ∨ x ∈ X2)
      as [Hin%gmultiset_disj_union_difference'|Hin%gmultiset_disj_union_difference']
      by multiset_solver.
    - left. exists (X1 ∖ {[+ x +]}). multiset_solver.
    - right. exists (X2 ∖ {[+ x +]}). multiset_solver.
  Qed.
End more_lemmas.

Section disj_union_list.
  Context `{Countable A}.
  Implicit Types X Y : gmultiset A.
  Implicit Types Xs Ys : list (gmultiset A).

  Lemma gmultiset_elem_of_disj_union_list Xs x :
    x ∈ ⋃+ Xs → ∃ X, {[+ x +]} ⊎ X ∈ Xs.
  Proof.
    induction Xs as [|X Xs]; [multiset_solver|simpl]; intros Hin.
    apply gmultiset_elem_of_disj_union in Hin as [Hin|Hin].
    - exists (X ∖ {[+ x +]}). rewrite <- gmultiset_disj_union_difference; multiset_solver.
    - apply IHXs in Hin as [X' Hin].
      exists X'. rewrite elem_of_cons. eauto.
  Qed.

  Lemma gmultiset_disj_union_list_elem_of Xs X x :
    ⋃+ Xs = X ⊎ {[+ x +]} → ∃ X', X' ⊎ {[+ x +]} ∈ Xs.
  Proof.
    intros HXs. assert (x ∈ ⋃+ Xs) as Hin by multiset_solver.
    apply gmultiset_elem_of_disj_union_list in Hin as [X' ?]. exists X'.
    by rewrite gmultiset_disj_union_comm.
  Qed.
End disj_union_list.