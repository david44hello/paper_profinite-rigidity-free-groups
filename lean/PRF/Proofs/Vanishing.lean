-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Proofs.FiniteCoefficients
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Tactic.Abel

/-!
# Vanishing of second cohomology by counting lifts

Given a two-cocycle, lift the free vertex generators and stable letter to
its extension. Each edge generator gives one defect in the coefficient
module. Two lifts with equal defects differ by a crossed homomorphism.
Formula (2) and the rank identity (7) force every possible defect tuple
to occur. Zero defect gives a splitting and hence a coboundary.
-/

@[expose] public section

namespace PRF
open groupCohomology Function
namespace ExtensionCount

section General

variable {G : Type} [Group G] {k : Type} [Field k] {M : Rep.{0} k G}

private structure Twist (c : cocycles₂ M) where
  base : G
  val : M

private theorem pair_eq {c : cocycles₂ M} {a b : Twist c}
    (h : a.base = b.base) (h' : a.val = b.val) : a = b := by
  cases a; cases b; congr

variable (c : cocycles₂ M)

private instance : Mul (Twist c) where
  mul a b := ⟨a.base * b.base, a.val + M.ρ a.base b.val - c (a.base, b.base)⟩

private instance : One (Twist c) where
  one := ⟨1, c (1, 1)⟩

private instance : Inv (Twist c) where
  inv a := ⟨a.base⁻¹, c (1, 1) + c (a.base⁻¹, a.base) - M.ρ a.base⁻¹ a.val⟩

private instance : Group (Twist c) := by
  refine Group.ofLeftAxioms ?_ ?_ ?_
  · rintro ⟨g,x⟩ ⟨h,y⟩ ⟨l,z⟩
    refine pair_eq (mul_assoc g h l) ?_
    change x + M.ρ g y - c (g,h) + M.ρ (g * h) z - c (g * h,l) =
      x + M.ρ g (y + M.ρ h z - c (h,l)) - c (g,h * l)
    have hc := (mem_cocycles₂_iff c).mp c.property g h l
    rw [map_mul M.ρ, Module.End.mul_apply, map_sub, map_add]
    calc
      _ = x + M.ρ g y + M.ρ g (M.ρ h z) - (c (g * h,l) + c (g,h)) := by abel
      _ = _ := by rw [hc]; abel
  · rintro ⟨g,x⟩
    refine pair_eq (one_mul g) ?_
    change c (1,1) + M.ρ 1 x - c (1,g) = x
    rw [map_one, Module.End.one_apply, cocycles₂_map_one_fst c g]
    abel
  · rintro ⟨g,x⟩
    refine pair_eq (inv_mul_cancel g) ?_
    change c (1,1) + c (g⁻¹,g) - M.ρ g⁻¹ x + M.ρ g⁻¹ x - c (g⁻¹,g) = c (1,1)
    abel

private def project : Twist c →* G := MonoidHom.mk' Twist.base (fun _ _ => rfl)

private theorem finite_crossed [Group.FG G] [Finite M] : Finite (crossedHoms M.ρ) := by
  obtain ⟨S, hS, fin⟩ := Monoid.fg_iff.mp
    (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  have : Finite S := fin
  refine Finite.of_injective (fun d : crossedHoms M.ρ => fun s : S => d.val s) ?_
  intro f g h
  apply Subtype.ext
  funext x
  have hx : x ∈ Submonoid.closure S := by rw [hS]; trivial
  induction hx using Submonoid.closure_induction with
  | mem x hmem => exact congrFun h ⟨x,hmem⟩
  | one =>
    have hz (d : crossedHoms M.ρ) : d.val 1 = 0 := by
      have he := d.property 1 1
      simpa only [one_mul, map_one, Module.End.one_apply, left_eq_add] using he
    rw [hz, hz]
  | mul x y _ _ hx hy => rw [f.property, g.property, hx, hy]

private theorem crossed_card [Group.FG G] [Finite k] [Module.Finite k M]
    {a : ℕ} (h : SameFiniteQuotients G (FreeGroup (Fin a))) :
    Nat.card (crossedHoms M.ρ) = Nat.card M ^ a := by
  have : Finite M := Module.finite_of_finite k
  have : Finite (crossedHoms M.ρ) := finite_crossed
  have : Module.Finite k (crossedHoms M.ρ) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := k), Module.natCard_eq_pow_finrank (K := k) (V := M),
    eq2_dim_proof h, ← pow_mul, mul_comm]

/-- A crossed map along a homomorphism out of a free group can be
prescribed freely on the generators. -/
theorem prescribe {L : Type} [Group L] [IsFreeGroup L] (j : L →* G)
    (d : IsFreeGroup.Generators L → M) :
    ∃ α : L → M, (∀ a b, α (a * b) = α a + M.ρ (j a) (α b)) ∧
      ∀ i, α (IsFreeGroup.of i) = d i := by
  let h : L →* Twist (0 : cocycles₂ M) :=
    IsFreeGroup.lift (fun i => ⟨j (IsFreeGroup.of i), d i⟩)
  have he : (project 0).comp h = j := by
    apply IsFreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply]
    unfold h
    rw [IsFreeGroup.lift_of]
    rfl
  refine ⟨fun a => (h a).val, ?_, ?_⟩
  · intro a b
    have hb : (h a).base = j a := DFunLike.congr_fun he a
    dsimp only
    rw [map_mul h]
    change (h a).val + M.ρ (h a).base (h b).val - 0 = _
    rw [sub_zero, hb]
  · intro i
    change (h (IsFreeGroup.of i)).val = _
    unfold h
    rw [IsFreeGroup.lift_of]

end General

section HNN

variable {n b : ℕ} {A B : Subgroup (FreeGroup (Fin n))} {φ : A ≃* B}

variable {k : Type} [Field k] {M : Rep.{0} k (HNNExtension (FreeGroup (Fin n)) A B φ)} (c : cocycles₂ M)

local notation "V" => FreeGroup (Fin n)
local notation "W" => HNNExtension (FreeGroup (Fin n)) A B φ
local notation "ι" => (HNNExtension.of (φ := φ))
local notation "τ" => (HNNExtension.t (φ := φ))

private def vertexLift (xs : Fin n → M) : V →* Twist c :=
  FreeGroup.lift fun i => ⟨ι (FreeGroup.of i), xs i⟩

private theorem vertex_proj (xs : Fin n → M) : (project c).comp (vertexLift c xs) = ι := by
  apply FreeGroup.ext_hom
  intro i
  rw [MonoidHom.comp_apply, vertexLift, FreeGroup.lift_apply_of]
  rfl

private def vertex (xs : Fin n → M) (v : V) : M := (vertexLift c xs v).val

private theorem vertex_gen (xs : Fin n → M) (i : Fin n) :
    vertex c xs (FreeGroup.of i) = xs i := by
  rw [vertex, vertexLift, FreeGroup.lift_apply_of]

private theorem vertex_mul (xs : Fin n → M) (u v : V) :
    vertex c xs (u * v) = vertex c xs u + M.ρ (ι u) (vertex c xs v) - c (ι u, ι v) := by
  have h (x : V) : (vertexLift c xs x).base = ι x := DFunLike.congr_fun (vertex_proj c xs) x
  unfold vertex
  rw [map_mul]
  change (vertexLift c xs u).val + M.ρ (vertexLift c xs u).base (vertexLift c xs v).val -
    c ((vertexLift c xs u).base, (vertexLift c xs v).base) = _
  rw [h, h]

/-- Difference of the translation parts of the two lifted sides of an edge relation. -/
def discrepancy (d : V → M) (z : M) (g : A) : M :=
  (z + M.ρ τ (d g) - c (τ, ι g)) -
    (d (φ g) + M.ρ (ι (φ g)) z - c (ι (φ g), τ))

/-- If all discrepancies vanish, the lifted vertex map and stable letter
give a splitting whose cochain restricts to the specified data. -/
theorem glue {I : Type} (y : I → A) (hy : Subgroup.closure (Set.range y) = ⊤)
    (d : V → M) (z : M)
    (hd : ∀ u v, d (u * v) = d u + M.ρ (ι u) (d v) - c (ι u, ι v))
    (hz : ∀ i, discrepancy c d z (y i) = 0) :
    ∃ D : W → M, (∀ u v, D (u * v) = D u + M.ρ u (D v) - c (u,v)) ∧
      (∀ v, D (ι v) = d v) ∧ D τ = z := by
  let s : Twist c := ⟨τ, z⟩
  let f : V →* Twist c := MonoidHom.mk' (fun v => ⟨ι v, d v⟩)
    (fun u v => pair_eq (map_mul ι u v) (hd u v))
  have hrel (a : A) : s * f a = f (φ a) * s := by
    let L := (MulAut.conj s).toMonoidHom.comp (f.comp A.subtype)
    let R := f.comp (B.subtype.comp φ.toMonoidHom)
    have he : L = R := by
      refine MonoidHom.eq_of_eqOn_dense hy ?_
      rintro _ ⟨i, rfl⟩
      change s * f (y i) * s⁻¹ = f (φ (y i))
      rw [mul_inv_eq_iff_eq_mul]
      exact pair_eq (HNNExtension.t_mul_of (φ := φ) (y i)) (sub_eq_zero.mp (hz i))
    exact mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun he a)
  let F : W →* Twist c := HNNExtension.lift f s hrel
  have hF : (project c).comp F = MonoidHom.id _ := by
    apply HNNExtension.hom_ext
    · apply DFunLike.ext
      intro v
      change project c (HNNExtension.lift f s hrel (ι v)) = ι v
      rw [HNNExtension.lift_of]
      rfl
    · change project c (HNNExtension.lift f s hrel τ) = τ
      rw [HNNExtension.lift_t]
      rfl
  have base (v : W) : (F v).base = v := DFunLike.congr_fun hF v
  refine ⟨fun v => (F v).val, ?_, ?_, ?_⟩
  · intro u v
    dsimp only
    rw [map_mul F]
    change (F u).val + M.ρ (F u).base (F v).val - c ((F u).base, (F v).base) = _
    rw [base, base]
  · intro v
    change (HNNExtension.lift f s hrel (ι v)).val = d v
    rw [HNNExtension.lift_of]
    rfl
  · change (HNNExtension.lift f s hrel τ).val = z
    rw [HNNExtension.lift_t]

/-- Lift arbitrary vertex generator data to the twisted multiplication. -/
theorem vertex_exists (xs : Fin n → M) :
    ∃ d : V → M, (∀ u v, d (u * v) = d u + M.ρ (ι u) (d v) - c (ι u, ι v)) ∧
       ∀ i, d (FreeGroup.of i) = xs i :=
  ⟨vertex c xs, vertex_mul c xs, vertex_gen c xs⟩

private def defects (y : Fin b → A) (xs : (Fin n → M) × M) : Fin b → M :=
  fun i => discrepancy c (vertex c xs.1) xs.2 (y i)

private def values (d : crossedHoms M.ρ) : (Fin n → M) × M :=
  (fun i => d.val (ι (FreeGroup.of i)), d.val τ)

/-- Equal defects imply that the difference extends to a crossed homomorphism. -/
private theorem difference (y : Fin b → A) (hy : Subgroup.closure (Set.range y) = ⊤)
    (x x' : (Fin n → M) × M) (he : defects c y x = defects c y x') :
    ∃ D : crossedHoms M.ρ, values D = x - x' := by
  let d := fun v => vertex c x.1 v - vertex c x'.1 v
  let z := x.2 - x'.2
  have hd (u v : V) :
      d (u * v) = d u + M.ρ (ι u) (d v) - (0 : cocycles₂ M) (ι u, ι v) := by
    dsimp only [d]
    rw [vertex_mul, vertex_mul, map_sub]
    change _ = _ - (0 : M)
    abel
  have hz (i : Fin b) : discrepancy (0 : cocycles₂ M) d z (y i) = 0 := by
    have hi := sub_eq_zero.mpr (congrFun he i)
    change discrepancy c (vertex c x.1) x.2 (y i) -
      discrepancy c (vertex c x'.1) x'.2 (y i) = 0 at hi
    rw [← hi]
    unfold discrepancy d z
    simp only [map_sub, show ∀ a, (0 : cocycles₂ M) a = 0 from fun _ => rfl]
    abel
  obtain ⟨D, hD, hV, ht⟩ := glue (0 : cocycles₂ M) y hy d z hd hz
  have hδ : D ∈ crossedHoms M.ρ := by
    intro g h
    rw [hD]
    exact sub_zero _
  refine ⟨⟨D, hδ⟩, Prod.ext (funext fun i => ?_) ht⟩
  change D (ι (FreeGroup.of i)) = x.1 i - x'.1 i
  rw [hV]
  unfold d
  rw [vertex_gen, vertex_gen]

/-- If each fiber translates into a set of the expected size, the total
cardinality forces every fiber to be nonempty. -/
private theorem surjective_of_differences {S D X : Type} [AddGroup S] [Finite S] [Finite D]
    [Finite X] [Nonempty X] (f : S → D) (L : X → S)
    (pair : ∀ s t, f s = f t → ∃ x, L x = s - t)
    (size : Nat.card S = Nat.card D * Nat.card X) : Surjective f := by
  classical
  let base := Function.invFun f
  have fixed (s : S) : f s = f (base (f s)) :=
    (Function.invFun_eq (f := f) (show ∃ t, f t = f s from ⟨s, rfl⟩)).symm
  choose d hd using fun s => pair s (base (f s)) (fixed s)
  let F := fun s => (f s, d s)
  have hi : Injective F := by
    intro s t he
    have h1 : f s = f t := congrArg Prod.fst he
    have h2 : d s = d t := congrArg Prod.snd he
    have h3 := congrArg L h2
    rw [hd, hd, h1] at h3
    exact sub_left_inj.mp h3
  let := Fintype.ofFinite S
  let := Fintype.ofFinite D
  let := Fintype.ofFinite X
  have hcard : Fintype.card S = Fintype.card (D × X) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod]
    exact size
  intro d₀
  obtain ⟨s, hs⟩ := ((Fintype.bijective_iff_injective_and_card F).mpr
    ⟨hi, hcard⟩).2 (d₀, Classical.arbitrary X)
  exact ⟨s, congrArg Prod.fst hs⟩

private theorem split [Finite k] [Module.Finite k M] [Group.FG W] {a : ℕ}
    (h : SameFiniteQuotients W (FreeGroup (Fin a)))
    (y : Fin b → A) (hy : Subgroup.closure (Set.range y) = ⊤) (hr : a + b = n + 1) :
    ⇑c ∈ coboundaries₂ M := by
  have : Finite M := Module.finite_of_finite k
  have : Finite (crossedHoms M.ρ) := finite_crossed
  have size : Nat.card ((Fin n → M) × M) =
      Nat.card (Fin b → M) * Nat.card (crossedHoms M.ρ) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
      crossed_card (M := M) h, ← pow_succ, ← pow_add, add_comm b a, hr]
  obtain ⟨x, hx⟩ := surjective_of_differences (defects c y) (values (M := M))
    (difference c y hy) size 0
  obtain ⟨D, hD, _, _⟩ := glue c y hy (vertex c x.1) x.2 (vertex_mul c x.1)
    (fun i => congrFun hx i)
  refine ⟨D, ?_⟩
  funext p
  change (d₁₂ M).hom D p = c p
  rw [d₁₂_hom_apply, hD]
  change _ = c (p.1,p.2)
  abel

end HNN

end ExtensionCount

/-- Vanishing for the HNN group in §9, directly from (1), (2), and (7)
via the inhomogeneous cochain definition of second group cohomology. -/
theorem sec9_H2_zero_HNN_proof {n a b : ℕ} {A B : Subgroup (FreeGroup (Fin n))} (φ : A ≃* B)
    [Group.FG (HNNExtension (FreeGroup (Fin n)) A B φ)]
    (h : SameFiniteQuotients (HNNExtension (FreeGroup (Fin n)) A B φ) (FreeGroup (Fin a)))
    (y : Fin b → A) (hy : Subgroup.closure (Set.range y) = ⊤) (hr : a + b = n + 1)
    (p : ℕ) [Fact p.Prime] (M : Rep (ZMod p) (HNNExtension (FreeGroup (Fin n)) A B φ))
    (hM : Module.Finite (ZMod p) M) : Subsingleton (groupCohomology M 2) := by
  have zero (x : groupCohomology M 2) : x = 0 := by
    induction x using H2_induction_on with
    | h c =>
      apply (H2π_eq_zero_iff c).mpr
      exact ExtensionCount.split c h y hy hr
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

end PRF
