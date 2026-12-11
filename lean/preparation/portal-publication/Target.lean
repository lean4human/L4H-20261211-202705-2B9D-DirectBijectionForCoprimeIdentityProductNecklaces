import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ),
    0 < n → Nat.Coprime (Nat.card G) n →
      let Words := {w : List G // w.length = n}
      let IdentityWords := {w : List G // w.length = n ∧ w.prod = 1}
      ∃ e : Words ≃ G × IdentityWords,
        ∀ (w v : Words) (k : ℕ), v.val = w.val.rotate k →
          (e v).1 = (e w).1 ∧ (e v).2.val = (e w).2.val.rotate k
