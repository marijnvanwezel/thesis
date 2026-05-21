(** This file includes a specification [cmp_spec] for comparing values based on
a given interpretation [I], a relation [R] that matches up with a HeapLang
implementation [cmp]. The file also provides an instance for the [≤] relation
on integers [Z].

This file was copied and modified from Actris (actris/utils/llist.v; commit
c9249305), licensed under BSD-3-Clause.
*)
From iris.heap_lang Require Export lang.
From iris.heap_lang Require Import proofmode notation.

Definition cmp_spec `{!heapGS Σ} {A} (I : A → val → iProp Σ)
    (R : relation A) `{!RelDecision R} (cmp : val) : iProp Σ :=
  (∀ x x' v v',
    {{{ I x v ∗ I x' v' }}}
      cmp v v'
    {{{ RET #(bool_decide (R x x')); I x v ∗ I x' v' }}})%I.

Definition IZ `{!heapGS Σ} (x : Z) (v : val) : iProp Σ := ⌜v = #x⌝%I.
Definition cmpZ : val := λ: "x" "y", "x" ≤ "y".

Lemma cmpZ_spec `{!heapGS Σ} : ⊢ cmp_spec IZ (≤)%Z cmpZ.
Proof.
  rewrite /IZ. iIntros (x x' v v' Φ [-> ->]) "!> HΦ".
  wp_lam. wp_pures. by iApply "HΦ".
Qed.

Definition prd_spec `{!heapGS Σ} {A} (I : A → val → iProp Σ)
    (P : A → Prop) `{∀ x, Decision (P x)} (prd : val) : iProp Σ :=
  (∀ x v,
    {{{ I x v }}}
      prd v
    {{{ RET #(bool_decide (P x)); I x v }}})%I.

