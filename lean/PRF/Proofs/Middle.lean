-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Proofs.NormalizerInG

/-!
# Finite families of middle factors

Each transition can be realized by a conjugator of the same nonzero
height. A repetition gives two conjugators of different heights taking
the initial factor to the same subgroup, contrary to the normalizer lemma.
-/

@[expose] public section
namespace PRF
universe u

private theorem conj_cancel {H : Type*} [Group H] (K L : Subgroup H) (x y : H)
    (h : K.map (MulAut.conj x).toMonoidHom = L.map (MulAut.conj y).toMonoidHom) :
    K.map (MulAut.conj (y⁻¹ * x)).toMonoidHom = L := by
  have hh (z : H) : (MulAut.conj (y⁻¹ * z)).toMonoidHom =
      (MulAut.conj y⁻¹).toMonoidHom.comp (MulAut.conj z).toMonoidHom := by
    rw [map_mul]
    rfl
  rw [hh, ← Subgroup.map_map, h, Subgroup.map_map, ← hh, inv_mul_cancel, map_one]
  exact Subgroup.map_id L

/-- The finite orbit contradiction at the end of Lemma 5.2. -/
theorem lemma_5_2_step_proof {G : Type u} [Group G] [Group.FG G] {r : ℕ} (hr : 2 ≤ r)
    (h : SameFiniteQuotients G (FreeGroup (Fin r))) (hres : ResiduallyP 2 G)
    (H : Subgroup G) [H.FiniteIndex] (χ : H →* Multiplicative ℤ) (t : H) (ht : χ t ≠ 1)
    (S : Finset (Subgroup H)) (hS : S.Nonempty)
    (hK : ∀ K ∈ S, K.FG ∧ K ≠ ⊥ ∧ K ≤ χ.ker)
    (hperm : ∀ K ∈ S, ∃ K' ∈ S, ∃ n ∈ χ.ker,
      K.map (MulAut.conj t).toMonoidHom = K'.map (MulAut.conj n).toMonoidHom) : False := by
  obtain ⟨K, hKS⟩ := hS
  have step (m : ℕ) : ∃ x : H, χ x = χ t ^ m ∧ K.map (MulAut.conj x).toMonoidHom ∈ S := by
    induction m with
    | zero =>
      refine ⟨1, by simp, ?_⟩
      rw [map_one]
      simpa only [show (1 : MulAut H).toMonoidHom = MonoidHom.id _ from rfl,
        Subgroup.map_id] using hKS
    | succ m ih =>
      obtain ⟨x, hx, hm⟩ := ih
      obtain ⟨L, hl, z, hz, he⟩ := hperm _ hm
      refine ⟨z⁻¹ * (t * x), ?_, ?_⟩
      · rw [map_mul, map_inv, MonoidHom.mem_ker.mp hz, inv_one, one_mul, map_mul, hx, pow_succ']
      · have he' : K.map (MulAut.conj (t * x)).toMonoidHom =
            L.map (MulAut.conj z).toMonoidHom := by
          rw [map_mul, ← he, Subgroup.map_map]
          rfl
        rw [conj_cancel K L _ _ he']
        exact hl
  choose x hx hmem using step
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun m : ℕ => (⟨_, hmem m⟩ : S))
  have hn : (x j)⁻¹ * x i ∈ Subgroup.normalizer (K : Set H) :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mpr
      (conj_cancel K K (x i) (x j) (congrArg Subtype.val he))
  obtain ⟨fg, ne, sub⟩ := hK K hKS
  have eq := lemma_5_1_in_G_proof hr h hres H χ K fg ne sub _ hn
  rw [map_mul, map_inv, inv_mul_eq_one, hx, hx] at eq
  have heights := congrArg Multiplicative.toAdd eq
  rw [toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul] at heights
  have ht' := mt toAdd_eq_zero.mp ht
  exact hij (Nat.cast_injective (R := ℤ) (mul_right_cancel₀ ht' heights.symm))

end PRF
