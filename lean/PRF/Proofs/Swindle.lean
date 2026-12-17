-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Countable
public import Mathlib.Logic.Equiv.Basic

/-!
# Proposition 7.1: the Eilenberg swindle

A countably generated projective module `P` becomes free after adding `ℕ →₀ R`:
`P × (ℕ →₀ R) ≃ ℕ →₀ R`.
-/

@[expose] public section

namespace PRF

universe u v

section Swindle

variable {R : Type u} [Ring R]

/-- `(ι →₀ M × N) ≃ (ι →₀ M) × (ι →₀ N)`. -/
private theorem finsupp_prod_split (ι M N : Type*) [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] :
    Nonempty ((ι →₀ M × N) ≃ₗ[R] (ι →₀ M) × (ι →₀ N)) :=
  ⟨LinearEquiv.ofLinearMap
    ((Finsupp.mapRange.linearMap (LinearMap.fst R M N)).prod
      (Finsupp.mapRange.linearMap (LinearMap.snd R M N)))
    ((Finsupp.mapRange.linearMap (LinearMap.inl R M N)).coprod
      (Finsupp.mapRange.linearMap (LinearMap.inr R M N)))
    (by ext <;> simp) (by ext <;> simp)⟩

/-- The shift: `M × (ℕ →₀ M) ≃ (ℕ →₀ M)`. -/
private theorem finsupp_shift (M : Type*) [AddCommGroup M] [Module R M] :
    Nonempty ((M × (ℕ →₀ M)) ≃ₗ[R] (ℕ →₀ M)) :=
  ⟨(LinearEquiv.prodComm R M (ℕ →₀ M)) ≪≫ₗ
    (LinearEquiv.prodCongr (LinearEquiv.refl R (ℕ →₀ M))
      (Finsupp.uniqueLinearEquiv R M PUnit.unit.{1}).symm) ≪≫ₗ
    (Finsupp.sumFinsuppLEquivProdFinsupp R).symm ≪≫ₗ
    Finsupp.domLCongr Equiv.natSumPUnitEquivNat.{0}⟩

/-- A countably generated module receives a surjection from `ℕ →₀ R`. -/
private theorem exists_surj_of_countable_span {P : Type v} [AddCommGroup P] [Module R P]
    (hP : ∃ s : Set P, s.Countable ∧ Submodule.span R s = ⊤) :
    ∃ f : (ℕ →₀ R) →ₗ[R] P, Function.Surjective f := by
  obtain ⟨s, hs, hspan⟩ := hP
  obtain ⟨g, hg⟩ := (hs.insert 0).exists_eq_range (Set.insert_nonempty 0 s)
  refine ⟨Finsupp.linearCombination R g, ?_⟩
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, ← hg, eq_top_iff, ← hspan]
  exact Submodule.span_mono (Set.subset_insert 0 s)

/-- A surjection with a section splits: `F ≃ ker f × P`. -/
private theorem split_of_section {F P : Type*} [AddCommGroup F] [Module R F] [AddCommGroup P]
    [Module R P] (f : F →ₗ[R] P) (l : P →ₗ[R] F) (hl : f ∘ₗ l = LinearMap.id) :
    Nonempty (F ≃ₗ[R] LinearMap.ker f × P) := by
  have h1 : ∀ x, f (l x) = x := LinearMap.congr_fun hl
  have hk : ∀ x, (LinearMap.id - l ∘ₗ f : F →ₗ[R] F) x ∈ LinearMap.ker f := by
    intro x; simp [h1]
  refine ⟨LinearEquiv.ofLinearMap
    ((LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - l ∘ₗ f : F →ₗ[R] F) hk).prod f)
    ((LinearMap.ker f).subtype.coprod l) ?_ ?_⟩
  · ext x
    · simp [LinearMap.mem_ker.mp x.2]
    · simp [LinearMap.mem_ker.mp x.2]
    · simp [h1]
    · simp [h1]
  · ext x
    simp

/-- A countably generated projective module is a direct summand of `ℕ →₀ R`. -/
private theorem exists_complement {P : Type v} [AddCommGroup P] [Module R P]
    [Module.Projective R P] (hP : ∃ s : Set P, s.Countable ∧ Submodule.span R s = ⊤) :
    ∃ Q : Submodule R (ℕ →₀ R), Nonempty ((ℕ →₀ R) ≃ₗ[R] Q × P) := by
  obtain ⟨f, hf⟩ := exists_surj_of_countable_span hP
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact ⟨LinearMap.ker f, split_of_section f l hl⟩

theorem prop71_swindle_proof {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    [Module.Projective R P] (hP : ∃ s : Set P, s.Countable ∧ Submodule.span R s = ⊤) :
    Nonempty (Module.Basis ℕ R (P × (ℕ →₀ R))) := by
  obtain ⟨Q, ⟨e₁⟩⟩ := exists_complement hP
  obtain ⟨e₂⟩ := finsupp_prod_split (R := R) ℕ Q P
  obtain ⟨sh⟩ := finsupp_shift (R := R) P
  -- `E : (ℕ →₀ R) ≃ (ℕ →₀ Q) × (ℕ →₀ P)`
  let E : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ Q) × (ℕ →₀ P) :=
    Finsupp.domLCongr Nat.pairEquiv.symm ≪≫ₗ Finsupp.curryLinearEquiv R ≪≫ₗ
      Finsupp.mapRange.linearEquiv e₁ ≪≫ₗ e₂
  -- `P × (ℕ →₀ R) ≃ (ℕ →₀ Q) × (P × (ℕ →₀ P)) ≃ (ℕ →₀ Q) × (ℕ →₀ P) ≃ ℕ →₀ R`
  let G : (P × (ℕ →₀ R)) ≃ₗ[R] (ℕ →₀ R) :=
    LinearEquiv.prodCongr (LinearEquiv.refl R P) E ≪≫ₗ
      (LinearEquiv.prodAssoc R P (ℕ →₀ Q) (ℕ →₀ P)).symm ≪≫ₗ
      LinearEquiv.prodCongr (LinearEquiv.prodComm R P (ℕ →₀ Q)) (LinearEquiv.refl R _) ≪≫ₗ
      LinearEquiv.prodAssoc R (ℕ →₀ Q) P (ℕ →₀ P) ≪≫ₗ
      LinearEquiv.prodCongr (LinearEquiv.refl R _) sh ≪≫ₗ E.symm
  exact ⟨Finsupp.basisSingleOne.map G.symm⟩

end Swindle

end PRF
