From iris.heap_lang Require Import proofmode notation.
From iris.heap_lang.lib Require Import assert.

Definition unwrap : val := λ: "o",
  match: "o" with
    NONE => assert: #false
  | SOME "v" => "v"
  end.

Lemma unwrap_spec `{!heapGS_gen hlc Σ} (v : val) :
  {{{ True }}}
    unwrap (SOMEV v)
  {{{ RET v; True }}}.
Proof.
  iIntros (Φ) "_ HΦ". wp_lam.
  wp_match. by iApply "HΦ".
Qed.
