module

public import FormalConjecturesUtil

namespace Probe542

#check @Nat.card_Icc
#check @Finset.card_Icc

theorem shapeA_rw (n : ℕ) : (Finset.Icc 1 n).card = n := by
  rw [Nat.card_Icc]

theorem shapeA_simp (n : ℕ) : (Finset.Icc 1 n).card = n := by
  simp

theorem shapeB_rw (n a : ℕ) : (Finset.Icc 1 (n / a)).card = n / a := by
  rw [Nat.card_Icc]

theorem shapeB_simp (n a : ℕ) : (Finset.Icc 1 (n / a)).card = n / a := by
  simp

theorem shapeB_simpNat (n a : ℕ) : (Finset.Icc 1 (n / a)).card = n / a := by
  simp [Nat.card_Icc]

theorem shapeB_bridge (n a : ℕ) : (Finset.Icc 1 (n / a)).card = n / a := by
  rw [← Nat.card_eq_fintype_card, Nat.card_Icc]

theorem shapeB_bridgeSimp (n a : ℕ) : (Finset.Icc 1 (n / a)).card = n / a := by
  simp only [← Nat.card_eq_fintype_card, Nat.card_Icc, Fintype.card_coe]

end Probe542
