-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.HNNExtension

/-!
# §8: the Frobenius-twisted action of an HNN extension

Proof of `sec8_frobenius_action`: the coordinatewise map `x ↦ x ^ p ^ e` is a `ZMod p`-linear
automorphism `T` of `K ^ n`, the representation `ρ` gives `V → GL_{ZMod p}(K ^ n)` by `mulVec`,
and the twisting hypothesis `ρ (φ a) = (ρ a).map (· ^ p ^ e)` is exactly the HNN relation
`T * R a = R (φ a) * T`, so `HNNExtension.lift` produces `σ`.
-/

@[expose] public section

namespace PRF

universe u v

section Frobenius

variable {p : ℕ} {K : Type v} [Field K] [Algebra (ZMod p) K] {n : ℕ}

/-- Multiplication by an invertible matrix, as a `ZMod p`-linear automorphism of `K ^ n`. -/
private noncomputable def mulVecEquiv (M : Matrix.GeneralLinearGroup (Fin n) K) :
    (Fin n → K) ≃ₗ[ZMod p] (Fin n → K) where
  toFun x := (M : Matrix (Fin n) (Fin n) K).mulVec x
  invFun x := ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec x
  map_add' x y := Matrix.mulVec_add _ x y
  map_smul' c x := Matrix.mulVec_smul _ c x
  left_inv x := by
    simp only [Matrix.mulVec_mulVec, Matrix.coe_units_inv, Matrix.nonsing_inv_mul _
      (Matrix.isUnits_det_units M), Matrix.one_mulVec]
  right_inv x := by
    simp only [Matrix.mulVec_mulVec, Matrix.coe_units_inv, Matrix.mul_nonsing_inv _
      (Matrix.isUnits_det_units M), Matrix.one_mulVec]

private lemma mulVecEquiv_apply (M : Matrix.GeneralLinearGroup (Fin n) K) (x : Fin n → K) :
    (mulVecEquiv (p := p) M) x = (M : Matrix (Fin n) (Fin n) K).mulVec x := rfl

/-- The group hom `V → GL_{ZMod p}(K ^ n)` induced by `ρ`. -/
private noncomputable def mulVecHom {V : Type u} [Group V]
    (ρ : V →* Matrix.GeneralLinearGroup (Fin n) K) :
    V →* ((Fin n → K) ≃ₗ[ZMod p] (Fin n → K)) where
  toFun g := mulVecEquiv (ρ g)
  map_one' := by
    ext x i
    simp [mulVecEquiv_apply]
  map_mul' g h := by
    ext x i
    simp [mulVecEquiv_apply, Matrix.mulVec_mulVec]

private lemma mulVecHom_apply {V : Type u} [Group V]
    (ρ : V →* Matrix.GeneralLinearGroup (Fin n) K) (g : V) (x : Fin n → K) :
    (mulVecHom (p := p) ρ g) x = ((ρ g : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K).mulVec x := rfl

variable [Fact p.Prime] [Fintype K] [CharP K p]

/-- The coordinatewise iterated Frobenius `x ↦ x ^ p ^ e`, as a `ZMod p`-linear map. -/
private noncomputable def frobLin (e : ℕ) : (Fin n → K) →ₗ[ZMod p] (Fin n → K) where
  toFun x i := x i ^ p ^ e
  map_add' x y := by
    funext i
    exact add_pow_char_pow (x i) (y i) p e
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Algebra.smul_def, mul_pow, ← map_pow,
      ZMod.pow_card_pow]

private lemma frobLin_bijective (e : ℕ) : Function.Bijective (frobLin (K := K) (n := n) (p := p) e) := by
  rw [← Finite.injective_iff_bijective]
  intro x y hxy
  funext i
  have hi := congrFun hxy i
  apply (iterateFrobenius K p e).injective
  simpa [iterateFrobenius_def, frobLin] using hi

/-- The coordinatewise iterated Frobenius, as a `ZMod p`-linear automorphism of `K ^ n`. -/
private noncomputable def frobEquiv (e : ℕ) : (Fin n → K) ≃ₗ[ZMod p] (Fin n → K) :=
  LinearEquiv.ofBijective (frobLin e) (frobLin_bijective e)

private lemma frobEquiv_apply (e : ℕ) (x : Fin n → K) (i : Fin n) :
    (frobEquiv (p := p) e) x i = x i ^ p ^ e := rfl

end Frobenius

theorem sec8_frobenius_action_proof {V : Type u} [Group V] {A B : Subgroup V} (φ : A ≃* B)
    {p : ℕ} [Fact p.Prime] {K : Type v} [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    {n : ℕ} (ρ : V →* Matrix.GeneralLinearGroup (Fin n) K) (e : ℕ)
    (hρ : ∀ a : A, ((ρ (φ a : V) : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((ρ (a : V) : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).map
        (fun x => x ^ p ^ e)) :
    ∃ σ : HNNExtension V A B φ →* ((Fin n → K) ≃ₗ[ZMod p] (Fin n → K)),
      (∀ (g : V) (x : Fin n → K), σ (HNNExtension.of g) x =
        ((ρ g : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec x) ∧
      ∀ (x : Fin n → K) (i : Fin n), σ HNNExtension.t x i = x i ^ p ^ e := by
  have hfrob : (⇑(iterateFrobenius K p e) : K → K) = fun x => x ^ p ^ e :=
    funext fun x => iterateFrobenius_def p e x
  have hrel : ∀ a : A, frobEquiv (p := p) (K := K) (n := n) e * mulVecHom (p := p) ρ (a : V) =
      mulVecHom (p := p) ρ (φ a : V) * frobEquiv e := by
    intro a
    ext x i
    simp only [LinearEquiv.mul_apply, frobEquiv_apply, mulVecHom_apply, hρ a]
    have key := RingHom.map_mulVec (iterateFrobenius K p e)
      ((ρ (a : V) : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) x i
    rw [hfrob] at key
    exact key
  refine ⟨HNNExtension.lift (mulVecHom (p := p) ρ) (frobEquiv e) hrel, ?_, ?_⟩
  · intro g x
    rw [HNNExtension.lift_of]
    rfl
  · intro x i
    rw [HNNExtension.lift_t]
    rfl

end PRF
