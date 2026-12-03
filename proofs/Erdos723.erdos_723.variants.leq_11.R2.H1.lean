import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

/-!
Step `Erdos723.erdos_723.variants.leq_11.R2.H1`: every order from 2 to 11 is a prime
power, or else 6 or 10.
-/

-- Step Erdos723.erdos_723.variants.leq_11.R2.H1: hypothesis H1 of reduction Erdos723.erdos_723.variants.leq_11.R2
-- Credit: @vincentkoc

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n hn1 hn2
  have hmem : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
      n = 11 := by omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Nat.prime_iff.mp (by decide : Nat.Prime 2)).isPrimePow
  · exact Or.inl (Nat.prime_iff.mp (by decide : Nat.Prime 3)).isPrimePow
  · exact Or.inl ⟨2, 2, Nat.prime_iff.mp (by decide : Nat.Prime 2), by decide, by norm_num⟩
  · exact Or.inl (Nat.prime_iff.mp (by decide : Nat.Prime 5)).isPrimePow
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (Nat.prime_iff.mp (by decide : Nat.Prime 7)).isPrimePow
  · exact Or.inl ⟨2, 3, Nat.prime_iff.mp (by decide : Nat.Prime 2), by decide, by norm_num⟩
  · exact Or.inl ⟨3, 2, Nat.prime_iff.mp (by decide : Nat.Prime 3), by decide, by norm_num⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (Nat.prime_iff.mp (by decide : Nat.Prime 11)).isPrimePow
