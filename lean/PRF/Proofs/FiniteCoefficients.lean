-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.SemidirectProduct
public import PRF.Defs
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

universe u v w z

/-!
# Joint images of maps to finite groups

For a finite target, the full tuple of maps has finite image. Taking that
image as a quotient of the other group transports all maps simultaneously.
In the other direction one gets a reverse injection. This compares entire
fibers of a finite lifting problem, without any compatibility choices on an
infinite inverse system.
-/

namespace PRF

open Function

variable {G : Type u} {F : Type v} {A : Type w} {B : Type z}
  [Group G] [Group F] [Group A] [Group B]

theorem finite_homs [Group.FG G] [Finite B] : Finite (G →* B) := by
  obtain ⟨ι, hι, π, hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  refine Finite.of_injective (fun f : G →* B => fun i : ι => f (π (FreeGroup.of i))) ?_
  intro f g he
  exact (MonoidHom.cancel_right hπ).mp (FreeGroup.ext_hom _ _ (congrFun he))

private theorem transfer_epi [Finite B]
    (same : ∀ (Q : Type) [Group Q] [Finite Q], (∃ q : G →* Q, Surjective q) →
      ∃ q : F →* Q, Surjective q)
    (p : G →* B) (hp : Surjective p) : ∃ q : F →* B, Surjective q := by
  have : Small.{0} B := Small.mk' (Finite.equivFin B)
  let e : B ≃* Shrink.{0} B := (Shrink.mulEquiv (α := B)).symm
  have : Finite (Shrink.{0} B) := Finite.of_equiv B e.toEquiv
  obtain ⟨q, hq⟩ := same (Shrink.{0} B) ⟨e.toMonoidHom.comp p, e.surjective.comp hp⟩
  exact ⟨e.symm.toMonoidHom.comp q, e.symm.surjective.comp hq⟩

private theorem joint_maps [Group.FG G] [Finite A] [Finite B]
    (same : ∀ (Q : Type) [Group Q] [Finite Q], (∃ q : G →* Q, Surjective q) →
      ∃ q : F →* Q, Surjective q)
    (s : G →* B) :
    ∃ (T : (G →* A) → (F →* A)) (t : F →* B), Injective T ∧
      (∀ x, ∃ y, t y = s x ∧ ∀ f, T f y = f x) ∧
      (∀ y, ∃ x, t y = s x ∧ ∀ f, T f y = f x) := by
  have := finite_homs (G := G) (B := A)
  let p : G →* B × ((G →* A) → A) := s.prod (MonoidHom.pi fun f => f)
  obtain ⟨q, hq⟩ := transfer_epi same p.rangeRestrict p.rangeRestrict_surjective
  let r := p.range.subtype.comp q
  let t := (MonoidHom.fst B ((G →* A) → A)).comp r
  let T := fun f : G →* A => (Pi.evalMonoidHom (fun _ : G →* A => A) f).comp
    ((MonoidHom.snd B ((G →* A) → A)).comp r)
  have forw (x : G) : ∃ y, t y = s x ∧ ∀ f, T f y = f x := by
    obtain ⟨y, hy⟩ := hq (p.rangeRestrict x)
    have he : r y = p x := congrArg Subtype.val hy
    exact ⟨y, congrArg Prod.fst he, fun f => congrArg (fun b => b.2 f) he⟩
  refine ⟨T, t, ?_, forw, ?_⟩
  · intro f g h
    apply DFunLike.ext
    intro x
    obtain ⟨y, _, hy⟩ := forw x
    rw [← hy f, ← hy g, h]
  · intro y
    obtain ⟨x, hx⟩ := (q y).property
    exact ⟨x, congrArg Prod.fst hx.symm, fun f => congrArg (fun b => b.2 f) hx.symm⟩

/-- The fibers over a fixed homomorphism correspond to the fibers over
a suitable map from the other group. -/
theorem lift_fiber_equiv [Group.FG G] [Group.FG F] [Finite A] [Finite B]
    (same : ∀ (Q : Type) [Group Q] [Finite Q], (∃ q : G →* Q, Surjective q) ↔
      ∃ q : F →* Q, Surjective q) (q : A →* B) (s : G →* B) :
    ∃ t : F →* B, Nonempty ({f : G →* A // q.comp f = s} ≃ {g : F →* A // q.comp g = t}) := by
  have := finite_homs (G := G) (B := A)
  obtain ⟨T, t, hT, hforw, hback⟩ := joint_maps (G := G) (F := F) (A := A)
    (fun Q _ _ => (same Q).mp) s
  obtain ⟨S, _, hS, _⟩ := joint_maps (G := F) (F := G) (A := A)
    (fun Q _ _ => (same Q).mpr) t
  have hsurj : Surjective T := by
    intro g
    obtain ⟨f, hf⟩ := Finite.surjective_of_injective (hS.comp hT) (S g)
    exact ⟨f, hS hf⟩
  refine ⟨t, ⟨Equiv.subtypeEquiv (Equiv.ofBijective T ⟨hT, hsurj⟩) ?_⟩⟩
  intro f
  change q.comp f = s ↔ q.comp (T f) = t
  constructor
  · intro he
    apply DFunLike.ext
    intro y
    obtain ⟨x, ht, hx⟩ := hback y
    rw [MonoidHom.comp_apply, ht, hx]
    exact DFunLike.congr_fun he x
  · intro he
    apply DFunLike.ext
    intro x
    obtain ⟨y, ht, hy⟩ := hforw x
    rw [MonoidHom.comp_apply, ← ht, ← hy]
    exact DFunLike.congr_fun he y

/-- Lifts from the free group amount to choosing one preimage per generator. -/
noncomputable def free_lift_equiv {a : ℕ} (q : A →* B) (t : FreeGroup (Fin a) →* B) :
    {g : FreeGroup (Fin a) →* A // q.comp g = t} ≃
      ((i : Fin a) → {x : A // q x = t (FreeGroup.of i)}) where
  toFun g i := ⟨g.val (FreeGroup.of i), DFunLike.congr_fun g.property _⟩
  invFun f := ⟨FreeGroup.lift (fun i => (f i).val), by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    exact (f i).property⟩
  left_inv g := by
    apply Subtype.ext
    apply FreeGroup.ext_hom
    intro i
    exact FreeGroup.lift_apply_of
  right_inv f := by
    funext i
    apply Subtype.ext
    exact FreeGroup.lift_apply_of

/-- Every finite embedding problem for a group with the same finite
quotients as a free group of finite rank has a solution. -/
theorem finite_lift [Group.FG G] [Finite A] [Finite B] {a : ℕ}
    (same : ∀ (Q : Type) [Group Q] [Finite Q], (∃ q : G →* Q, Surjective q) ↔
      ∃ q : FreeGroup (Fin a) →* Q, Surjective q)
    (q : A →* B) (hq : Surjective q) (s : G →* B) : ∃ g : G →* A, q.comp g = s := by
  obtain ⟨t, ⟨e⟩⟩ := lift_fiber_equiv same q s
  choose f hf using fun i => hq (t (FreeGroup.of i))
  let g := e.symm ((free_lift_equiv q t).symm fun i => ⟨f i, hf i⟩)
  exact ⟨g.val, g.property⟩

end PRF

/-!
# Crossed homomorphisms with finite coefficients

A crossed homomorphism lifts the action to an affine action. Transferring
the fiber of this lifting problem to a free group gives one independent
translation per generator.
-/

namespace PRF

open Multiplicative

section
variable {G : Type*} [Group G] {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]

private def autAction (ρ : Representation k G M) : G →* MulAut (Multiplicative M) :=
  MonoidHom.mk' (fun g => AddEquiv.toMultiplicative
      (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom g)).toAddEquiv) (by
    intro g h
    apply MulEquiv.ext
    intro m
    change ofAdd (ρ (g * h) m.toAdd) = ofAdd (ρ g (ρ h m.toAdd))
    rw [map_mul ρ]
    rfl)

private abbrev AffineGroup (M : Type*) [AddCommGroup M] :=
  SemidirectProduct (Multiplicative M) (MulAut (Multiplicative M)) (MonoidHom.id _)

private def projection (M : Type*) [AddCommGroup M] :
    AffineGroup M →* MulAut (Multiplicative M) := SemidirectProduct.rightHom

private def affineLifts (ρ : Representation k G M) :
    crossedHoms ρ ≃ {f : G →* AffineGroup M // (projection M).comp f = autAction ρ} where
  toFun c := ⟨MonoidHom.mk' (fun g => ⟨ofAdd (c.val g), autAction ρ g⟩) (by
    intro g h
    exact SemidirectProduct.ext (congrArg ofAdd (c.property g h)) (map_mul (autAction ρ) g h)),
    DFunLike.ext _ _ fun _ => rfl⟩
  invFun f := ⟨fun g => (f.val g).left.toAdd, by
    intro g h
    have hr : (f.val g).right = autAction ρ g := DFunLike.congr_fun f.property g
    dsimp only
    rw [map_mul f.val, SemidirectProduct.mul_left, hr]
    rfl⟩
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    apply DFunLike.ext
    intro g
    exact SemidirectProduct.ext rfl (DFunLike.congr_fun f.property g).symm

private def translationFiber (s : MulAut (Multiplicative M)) :
    {x : AffineGroup M // projection M x = s} ≃ M where
  toFun x := x.val.left.toAdd
  invFun m := ⟨⟨ofAdd m, s⟩, rfl⟩
  left_inv x := Subtype.ext (SemidirectProduct.ext rfl x.property.symm)
  right_inv _ := rfl

end

/-- Formula (2), from the finite quotient data. -/
theorem eq2_dim_proof {U : Type u} [Group U] [Group.FG U] {a : ℕ}
    (h : SameFiniteQuotients U (FreeGroup (Fin a))) {k : Type v} [Field k] [Finite k]
    {M : Type w} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (ρ : Representation k U M) :
    Module.finrank k (crossedHoms ρ) = a * Module.finrank k M := by
  have : Finite M := Module.finite_of_finite k
  have : Finite (Multiplicative M) := Finite.of_equiv M ofAdd
  have : Finite (AffineGroup M) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨t, ⟨e⟩⟩ := lift_fiber_equiv (G := U) (F := FreeGroup (Fin a)) h
    (projection M) (autAction ρ)
  let e' : crossedHoms ρ ≃ (Fin a → M) := (affineLifts ρ).trans <| e.trans <|
    (free_lift_equiv (projection M) t).trans <|
      Equiv.piCongrRight fun i => translationFiber (t (FreeGroup.of i))
  have : Finite (crossedHoms ρ) := Finite.of_equiv _ e'.symm
  have : Module.Finite k (crossedHoms ρ) := Module.Finite.of_finite
  have hc := Nat.card_congr e'
  rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := k),
    Module.natCard_eq_pow_finrank (K := k) (V := M), ← pow_mul, mul_comm] at hc
  let := Fintype.ofFinite k
  exact (Nat.pow_right_inj (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card)).mp hc

/-- Lifting through a surjective intertwiner, using the joint finite
image of both actions as the common linear part of two affine groups. -/
theorem eq2_surj_proof {U : Type u} [Group U] [Group.FG U] {a : ℕ}
    (h : SameFiniteQuotients U (FreeGroup (Fin a))) {k : Type v} [Field k] [Finite k]
    {M N : Type w} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [FiniteDimensional k N]
    (ρ : Representation k U M) (σ : Representation k U N) (f : M →ₗ[k] N)
    (hf : Function.Surjective f) (hfeq : ∀ (g : U) (m : M), f (ρ g m) = σ g (f m))
    (c : U → N) (hc : c ∈ crossedHoms σ) :
    ∃ c' ∈ crossedHoms ρ, (fun g => f (c' g)) = c := by
  have : Finite M := Module.finite_of_finite k
  have : Finite N := Module.finite_of_finite k
  have : Finite (Multiplicative M) := Finite.of_equiv M ofAdd
  have : Finite (Multiplicative N) := Finite.of_equiv N ofAdd
  let τ := (autAction ρ).prod (autAction σ)
  let α : τ.range →* MulAut (Multiplicative M) := (MonoidHom.fst _ _).comp τ.range.subtype
  let β : τ.range →* MulAut (Multiplicative N) := (MonoidHom.snd _ _).comp τ.range.subtype
  let D := SemidirectProduct (Multiplicative M) τ.range α
  let E := SemidirectProduct (Multiplicative N) τ.range β
  have : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let F : Multiplicative M →* Multiplicative N :=
    MonoidHom.mk' (fun x => ofAdd (f x.toAdd))
      (fun x y => congrArg ofAdd (map_add f x.toAdd y.toAdd))
  let q : D →* E := SemidirectProduct.map F (MonoidHom.id _) (by
    intro z
    obtain ⟨g, hg⟩ := z.property
    have he : z = τ.rangeRestrict g := Subtype.ext hg.symm
    subst z
    exact DFunLike.ext _ _ fun (m : Multiplicative M) => congrArg ofAdd (hfeq g m.toAdd))
  have hq : Function.Surjective q := by
    intro w
    obtain ⟨m, hm⟩ := hf w.left.toAdd
    exact ⟨⟨ofAdd m, w.right⟩, SemidirectProduct.ext (congrArg ofAdd hm) rfl⟩
  let φ : U →* E := MonoidHom.mk' (fun g => ⟨ofAdd (c g), τ.rangeRestrict g⟩)
    (fun g x => SemidirectProduct.ext (congrArg ofAdd (hc g x)) (map_mul τ.rangeRestrict g x))
  obtain ⟨ψ, hψ⟩ := finite_lift (G := U) (a := a) h q hq φ
  refine ⟨fun g => (ψ g).left.toAdd, ?_, ?_⟩
  · intro g x
    have hr : (ψ g).right = τ.rangeRestrict g :=
      congrArg SemidirectProduct.right (DFunLike.congr_fun hψ g)
    dsimp only
    rw [map_mul ψ, SemidirectProduct.mul_left, hr]
    rfl
  · funext g
    exact congrArg (fun w : E => w.left.toAdd) (DFunLike.congr_fun hψ g)

end PRF

/-!
# Normalizers in the kernel of an integral character

The argument uses only the two-primary part of the residual condition. On a
finitely generated group some fixed positive power of an automorphism fixes
all binary characters at once. A crossed lift to a cyclic permutation module
of twice the absolute height of this power would then have zero augmentation.
-/

namespace PRF

open Multiplicative

variable {H : Type*} [Group H]

private theorem character_period (C : Subgroup H) (hC : C.FG) (a : MulAut C) :
    ∃ n : ℕ, 0 < n ∧ ∀ (f : C →* Multiplicative (ZMod 2)) (c : C), f ((a ^ n) c) = f c := by
  have : Group.FG C := (Group.fg_iff_subgroup_fg C).mpr hC
  have : Finite (C →* Multiplicative (ZMod 2)) := finite_homs
  let σ : Equiv.Perm (C →* Multiplicative (ZMod 2)) := a.symm.monoidHomCongrLeftEquiv
  have eval (n : ℕ) (f : C →* Multiplicative (ZMod 2)) (c : C) :
      ((σ ^ n) f) c = f ((a ^ n) c) := by
    induction n generalizing c with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' σ, pow_succ a]
      exact ih (a c)
  refine ⟨orderOf σ, orderOf_pos σ, fun f c => ?_⟩
  rw [← eval, pow_orderOf_eq_one]
  rfl

private theorem detecting_character
    (res : ∀ x : H, x ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q)
        (_ : IsPGroup 2 Q) (π : H →* Q), π x ≠ 1)
    (C : Subgroup H) (hne : C ≠ ⊥) :
    ∃ (U : Subgroup H) (_ : U.FiniteIndex) (inc : C ≤ U)
      (f : U →* Multiplicative (ZMod 2)) (c : C), f (Subgroup.inclusion inc c) ≠ 1 := by
  let := (C.nontrivial_iff_ne_bot).mpr hne
  obtain ⟨x, hx⟩ := exists_ne (1 : C)
  obtain ⟨Q, instQ, finQ, pQ, π, hπ⟩ := res x (fun he => hx (Subtype.ext he))
  let P := C.map π
  have hP : P ≠ ⊥ := by
    intro he
    have hxP : π x ∈ P := Subgroup.mem_map.mpr ⟨x, x.property, rfl⟩
    exact hπ (by simpa [he] using hxP)
  have htwo := pQ.to_subgroup P
  let := htwo.isNilpotent
  obtain ⟨D, hD, hnD⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card
    (htwo.card_eq_or_dvd.resolve_left (mt P.eq_bot_iff_card.mpr hP))
  let e : (P ⧸ D) ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq (D.index_eq_card.symm.trans hD) (Nat.card_zmod 2)
  let f : P →* Multiplicative (ZMod 2) := e.toMonoidHom.comp (QuotientGroup.mk' D)
  have hsurj : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective D)
  obtain ⟨y, hy⟩ := exists_ne (1 : Multiplicative (ZMod 2))
  obtain ⟨b, hb⟩ := hsurj y
  obtain ⟨c, hc, hbc⟩ := Subgroup.mem_map.mp b.property
  let U := P.comap π
  have inc : C ≤ U := fun u hu => Subgroup.mem_map.mpr ⟨u, hu, rfl⟩
  let q : U →* P := (π.comp U.subtype).codRestrict P (fun u => u.property)
  refine ⟨U, inferInstance, inc, f.comp q, ⟨c, hc⟩, ?_⟩
  have eq : q (Subgroup.inclusion inc ⟨c, hc⟩) = b := Subtype.ext hbc
  rw [MonoidHom.comp_apply, eq, hb]
  exact hy

private theorem shift_sum_zero (h : ℤ) (hh : h ≠ 0)
    [NeZero (h.natAbs + h.natAbs)] (d : ZMod (h.natAbs + h.natAbs) → ZMod 2)
    (hd : ∀ i, d (i + h) = d i) : ∑ i, d i = 0 := by
  let n := h.natAbs + h.natAbs
  have hp := Int.natAbs_pos.mpr hh
  have hn : (h : ZMod n) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (ZMod n) n, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.not_dvd_of_pos_of_lt hp (by dsimp [n]; omega)
  have hdbl : (h : ZMod n) + h = 0 := by
    rw [← Int.cast_add, CharP.intCast_eq_zero_iff (ZMod n) n]
    rcases Int.natAbs_eq h with he | he
    · exact ⟨1, by dsimp [n]; omega⟩
    · exact ⟨-1, by dsimp [n]; omega⟩
  refine Finset.sum_ninvolution (fun i => i + h) ?_ ?_ (fun i => Finset.mem_univ _) ?_
  · intro i
    rw [hd, ← neg_eq_iff_add_eq_zero, ZMod.neg_eq_self_mod_two]
  · intro i _
    exact fun hi => hn (add_eq_left.mp hi)
  · intro i
    rw [add_assoc, hdbl, add_zero]

/-- Lemma 5.1. For a residually 2 group it suffices that binary characters
of finite-index subgroups lift under augmentation for the indicated finite
cyclic permutation modules. This is the special case of crossed-homomorphism
lifting used here, with indices translated by the integral character. -/
private theorem normalizer_height_zero (χ : H →* Multiplicative ℤ)
    (res : ∀ x : H, x ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q)
        (_ : IsPGroup 2 Q) (π : H →* Q), π x ≠ 1)
    (lift : ∀ (U : Subgroup H), U.FiniteIndex → ∀ (f : U →* Multiplicative (ZMod 2))
        (n : ℕ) [NeZero n], ∃ δ : U → ZMod n → ZMod 2,
          (∀ x y i, δ (x * y) i = δ x i + δ y (i + ((χ x).toAdd : ZMod n))) ∧
          ∀ x, ∑ i, δ x i = (f x).toAdd)
    (C : Subgroup H) (hfg : C.FG) (hne : C ≠ ⊥) (hk : C ≤ χ.ker)
    (v : H) (hv : v ∈ Subgroup.normalizer C) : χ v = 1 := by
  by_contra hχ
  obtain ⟨U, hU, inc, f, c, hc⟩ := detecting_character res C hne
  obtain ⟨m, hm, _, hmU⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hU.index_ne_zero v
  let a : Subgroup.normalizer C := ⟨v ^ m, Subgroup.pow_mem _ hv m⟩
  obtain ⟨l, hl, hfix⟩ := character_period C hfg (C.normalizerMonoidHom a)
  let w : U := ⟨(v ^ m) ^ l, U.pow_mem hmU l⟩
  let c' := (C.normalizerMonoidHom a ^ l) c
  let ι := Subgroup.inclusion inc
  have comm : ι c' * w = w * ι c := by
    apply Subtype.ext
    dsimp only [c']
    rw [← map_pow]
    change (w.val * c.val * w.val⁻¹) * w.val = w.val * c.val
    rw [inv_mul_cancel_right]
  let h := (χ w).toAdd
  have hh : h ≠ 0 := by
    change (χ ((v ^ m) ^ l)).toAdd ≠ 0
    rw [map_pow χ, map_pow χ, toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul]
    exact mul_ne_zero (by omega) (mul_ne_zero (by omega) (mt toAdd_eq_zero.mp hχ))
  let n := h.natAbs + h.natAbs
  have hn : NeZero n := ⟨by unfold n; have := Int.natAbs_pos.mpr hh; omega⟩
  obtain ⟨δ, hmul, hsum⟩ := lift U hU f n
  have hzero (b : C) : χ (ι b) = 1 := hk b.property
  have hshift (i : ZMod n) : δ (ι c) (i + h) = δ (ι c) i := by
    let ψ : C →* Multiplicative (ZMod 2) :=
      MonoidHom.mk' (fun b => ofAdd (δ (ι b) i)) (by
        intro x y
        rw [map_mul, hmul, hzero, toAdd_one, Int.cast_zero, add_zero]
        rfl)
    have hc' : δ (ι c') i = δ (ι c) i := congrArg toAdd (hfix ψ c)
    have he := congrArg (fun x => δ x i) comm
    rw [hmul, hmul, hzero, toAdd_one, Int.cast_zero, add_zero, hc', add_comm (δ (ι c) i)] at he
    exact (add_left_cancel he).symm
  apply hc
  apply toAdd_eq_zero.mp
  rw [← hsum]
  exact shift_sum_zero h hh (δ (ι c)) hshift

/-- Lemma 5.1. Use the permutation module of a cyclic quotient of the height
character. The opposite shift convention gives the same augmentation. -/
theorem lemma_5_1_proof {H : Type u} [Group H] [Group.FG H]
    (hfq : ∀ U : Subgroup H, U.FiniteIndex → ∃ a : ℕ, SameFiniteQuotients U (FreeGroup (Fin a)))
    (hres : ResiduallyP 2 H) (χ : H →* Multiplicative ℤ)
    (C : Subgroup H) (hC : C.FG) (hne : C ≠ ⊥) (hCN : C ≤ χ.ker)
    (v : H) (hv : v ∈ Subgroup.normalizer (C : Set H)) : χ v = 1 := by
  apply normalizer_height_zero χ _ _ C hC hne hCN v hv
  · intro x hx
    obtain ⟨Q, inst, fin, hp, π, hπ⟩ := hres x hx
    exact ⟨Q, inst, fin, hp, π, hπ⟩
  · intro U hU f n hn
    obtain ⟨a, ha⟩ := hfq U hU
    let ρ : Representation (ZMod 2) U (ZMod n → ZMod 2) :=
      { toFun := fun g => LinearMap.pi fun i =>
          LinearMap.proj (i + ((χ g).toAdd : ZMod n))
        map_one' := by
          apply LinearMap.ext
          intro m
          funext i
          change m (i + ((χ (U.subtype 1)).toAdd : ZMod n)) = m i
          rw [map_one, map_one, toAdd_one, Int.cast_zero, add_zero]
        map_mul' := by
          intro g h
          apply LinearMap.ext
          intro m
          funext i
          change m (i + ((χ (U.subtype (g * h))).toAdd : ZMod n)) =
            m (i + ((χ g).toAdd : ZMod n) + ((χ h).toAdd : ZMod n))
          rw [map_mul U.subtype, map_mul χ, toAdd_mul, Int.cast_add, add_assoc]
          rfl }
    let σ := Representation.trivial (ZMod 2) U (ZMod 2)
    let aug : (ZMod n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun m => ∑ i, m i
        map_add' := by intro m l; simp [Finset.sum_add_distrib]
        map_smul' := by intro r m; simp [Finset.mul_sum] }
    have hs : Function.Surjective aug := by
      intro z
      refine ⟨fun i => if i = 0 then z else 0, ?_⟩
      change (∑ i : ZMod n, if i = 0 then z else 0) = z
      simp
    have hi (g : U) (m : ZMod n → ZMod 2) : aug (ρ g m) = σ g (aug m) :=
      Equiv.sum_comp (Equiv.addRight ((χ g).toAdd : ZMod n)) m
    have hf : (fun g => (f g).toAdd) ∈ crossedHoms σ := by
      intro g h
      exact congrArg toAdd (map_mul f g h)
    obtain ⟨δ, hd, he⟩ := eq2_surj_proof ha ρ σ aug hs hi _ hf
    exact ⟨δ, fun x y i => congrFun (hd x y) i, fun x => congrFun he x⟩

end PRF

namespace PRF

/-- The kernel of the principal crossed homomorphism map consists precisely
of the fixed vectors. Thus rank-nullity and (2) give the formula of §9. -/
theorem sec9_dim_H1_proof {U : Type u} [Group U] [Group.FG U] {a : ℕ}
    (h : SameFiniteQuotients U (FreeGroup (Fin a))) {k : Type v} [Field k] [Finite k]
    {M : Type w} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (ρ : Representation k U M) :
    (Module.finrank k (crossedHoms ρ) : ℤ) - Module.finrank k (principalCrossedHoms ρ) =
      ((a : ℤ) - 1) * Module.finrank k M + Module.finrank k ρ.invariants := by
  let d : M →ₗ[k] (U → M) := LinearMap.pi fun g : U => ρ g - LinearMap.id
  have hk : LinearMap.ker d = ρ.invariants := by
    ext m
    change (fun g => ρ g m - m) = (0 : U → M) ↔ ∀ g, ρ g m = m
    simp [funext_iff, sub_eq_zero]
  have hdim := LinearMap.finrank_range_add_finrank_ker d
  rw [hk] at hdim
  change (Module.finrank k (crossedHoms ρ) : ℤ) - Module.finrank k (LinearMap.range d) = _
  rw [eq2_dim_proof h, Nat.cast_mul, sub_mul, one_mul]
  omega

end PRF
