From stdpp Require Import list.

Section definitions.
  (** The function [find_index P xs] returns the first index [i] whose element
  satisfies the predicate [P]. *)
  Definition find_index {A} P `{∀ x, Decision (P x)} : list A → option nat :=
    fix go xs :=
    match xs with
    | [] => None
    | x :: xs => if decide (P x) then Some 0 else S <$> go xs
    end.
  Global Instance: Params (@find_index) 3 := {}.

  Fixpoint fst_list {A B} (xs : list (A * B)) : list A :=
    match xs with
    | [] => []
    | x :: xs => x.1 :: fst_list xs
    end.
End definitions.

Section find_index_lemmas.
  Context {A : Type} (P : A → Prop) `{!∀ x, Decision (P x)}.

  Implicit Types x y z : A.
  Implicit Types xs ys : list A.

  Lemma find_index_Some xs i :
    find_index P xs = Some i ↔
      ∃ x, xs !! i = Some x ∧ P x ∧ ∀ j y, xs !! j = Some y → j < i → ¬P y.
  Proof.
    revert i. induction xs as [|y xs IH]; intros i; csimpl; [naive_solver|].
    case_decide.
    - split; [naive_solver lia|]. intros (x & HI & HP & Hlt).
      destruct i as [|i]; simplify_eq/=; [done|].
      destruct (Hlt 0 y); naive_solver lia.
    - split.
      * intros (i' & Hl & ?)%fmap_Some; simplify_eq/=.
        apply IH in Hl as (? & ? & HP & Hlt). exists x. split_and!; [done..|].
        intros [|j] ?; naive_solver lia.
      *  intros (? & ? & HP & Hlt). destruct i as [|i]; simplify_eq/=; [done|].
        rewrite (proj2 (IH i)); [done|]. exists x. split_and!; [done..|].
        intros j z ???. destruct (Hlt (S j) z); naive_solver lia.
  Qed.
  Lemma find_index_elem_of l x : x ∈ l → P x → is_Some (find_index P l).
  Proof.
    induction 1 as [|x y l ? IH]; intros; simplify_option_eq; eauto.
    by destruct IH as [HP ->].
  Qed.
  Lemma find_index_None xs :
    find_index P xs = None ↔ Forall (λ x, ¬P x) xs.
  Proof.
    rewrite eq_None_not_Some, Forall_forall. split.
    - intros Hxs x Hx HP. destruct Hxs. eauto using find_index_elem_of.
    - intros Hx [? (?&?%list_elem_of_lookup_2&?&_)%find_index_Some].
      naive_solver.
  Qed.
  Lemma find_index_head x xs : P x → find_index P (x :: xs) = Some 0.
  Proof. intros HP. simpl. by rewrite decide_True. Qed.
  Lemma find_index_not_head x xs i :
    ¬P x →
    find_index P (x :: xs) = Some i ↔ find_index P xs = Some (i - 1) ∧ i ≥ 1.
  Proof.
    simpl. intros HP. split.
    - intros Hf. rewrite decide_False in Hf; [|done].
      apply fmap_Some in Hf as (x' & Hf & ->).
      replace (S x' - 1) with x' by lia. naive_solver lia.
    - intros [Hf Hgte]. rewrite decide_False; [|done].
      apply fmap_Some. exists (i - 1). naive_solver lia.
  Qed.
End find_index_lemmas.
