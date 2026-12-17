-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Proofs.Vanishing
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# From a finite image of top cohomology to finite coefficients

We use edge discrepancies as coordinates for top cohomology. A discrepancy
can be freely prescribed on an edge basis, using normalized functions on the
group. Passing to the finite quotient through which the detecting action
factors kills precisely a span of differences of right translations. These
differences lift from edge coordinates to cohomology and are invisible to
the detecting map.
-/

@[expose] public section
noncomputable section

namespace PRF
namespace EdgeDetection
open groupCohomology Function ExtensionCount CategoryTheory

section Functions
variable {G L : Type} [Group G] [Group L] {k : Type} [Field k] (M : Rep.{0} k G)

/-- Functions on the group modulo the orbit functions, represented by
the unique member of each coset vanishing at the identity. -/
private def normalized : AddSubgroup (G → M) where
  carrier := {z | z 1 = 0}
  zero_mem' := rfl
  add_mem' := by intro z f hz hf; exact (congrArg₂ (· + ·) hz hf).trans (add_zero _)
  neg_mem' := by intro z hz; exact (congrArg Neg.neg hz).trans neg_zero

private def shift (g : G) : normalized M →+ normalized M where
  toFun z := ⟨fun x => z.val (x * g) - M.ρ x (z.val g), by
    change z.val (1 * g) - M.ρ 1 (z.val g) = 0
    rw [one_mul, map_one, Module.End.one_apply, sub_self]⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    change (0 : M) - M.ρ x 0 = 0
    rw [map_zero, sub_zero]
  map_add' z f := by
    apply Subtype.ext
    funext x
    change (z.val (x * g) + f.val (x * g)) - M.ρ x (z.val g + f.val g) =
      (z.val (x * g) - M.ρ x (z.val g)) + (f.val (x * g) - M.ρ x (f.val g))
    rw [map_add]
    abel

private theorem shift_one (z : normalized M) : shift M 1 z = z := by
  apply Subtype.ext
  funext x
  change z.val (x * 1) - M.ρ x (z.val 1) = z.val x
  rw [mul_one, show z.val 1 = 0 from z.property, map_zero, sub_zero]

private theorem shift_mul (g h : G) (z : normalized M) :
    shift M (g * h) z = shift M g (shift M h z) := by
  apply Subtype.ext
  funext x
  change z.val (x * (g * h)) - M.ρ x (z.val (g * h)) =
    z.val (x * g * h) - M.ρ (x * g) (z.val h) -
      M.ρ x (z.val (g * h) - M.ρ g (z.val h))
  rw [mul_assoc, map_mul M.ρ, Module.End.mul_apply, map_sub]
  abel

private def shiftAction : G →* MulAut (Multiplicative (normalized M)) :=
  MonoidHom.mk' (fun g => AddEquiv.toMultiplicative
    { toFun := shift M g
      invFun := shift M g⁻¹
      left_inv := fun z => by rw [← shift_mul, inv_mul_cancel, shift_one]
      right_inv := fun z => by rw [← shift_mul, mul_inv_cancel, shift_one]
      map_add' := map_add _ })
    (fun g h => MulEquiv.ext (fun z => congrArg Multiplicative.ofAdd (shift_mul M g h z.toAdd)))

private theorem potential (j : L →* G) (hj : Injective j) (α : L → M)
    (ha : ∀ a b, α (a * b) = α a + M.ρ (j a) (α b)) :
    ∃ z : normalized M, (∀ a, z.val (j a) = α a) ∧ ∀ a, shift M (j a) z = z := by
  classical
  let x₀ : G ⧸ j.range := ↑(1 : G)
  let s : G ⧸ j.range → G := fun x => if x = x₀ then 1 else x.out
  have hs (x : G ⧸ j.range) : (↑(s x) : G ⧸ j.range) = x := by
    by_cases h : x = x₀
    · subst x; simp [s, x₀]
    · simp [s, h]
  let r (x : G) := s (x : G ⧸ j.range)
  have hr (x : G) : ∃ a, j a = (r x)⁻¹ * x :=
    MonoidHom.mem_range.mp (QuotientGroup.eq.mp (hs (x : G ⧸ j.range)))
  choose t ht using hr
  have ht' (x : G) : r x * j (t x) = x := by rw [ht, mul_inv_cancel_left]
  have hr' (x : G) (a : L) : r (x * j a) = r x := by
    unfold r
    rw [QuotientGroup.mk_mul_of_mem _ (show j a ∈ j.range from ⟨a, rfl⟩)]
  have hm (x : G) (a : L) : t (x * j a) = t x * a := by
    apply hj
    rw [map_mul j, ht, ht, hr', mul_assoc]
  let z (x : G) := M.ρ (r x) (α (t x))
  have h0 : z 1 = 0 := by
    have h1 : r 1 = 1 := by change s x₀ = 1; simp [s]
    have ht1 : t 1 = 1 := hj (by rw [ht, h1, inv_one, one_mul, map_one])
    have ha1 : α 1 = 0 := by
      simpa only [one_mul, map_one, Module.End.one_apply, left_eq_add] using ha 1 1
    unfold z
    rw [ht1, ha1, map_zero]
  have step (x : G) (a : L) : z (x * j a) = z x + M.ρ x (α a) := by
    unfold z
    rw [hm, hr', ha, map_add, ← Module.End.mul_apply, ← map_mul M.ρ, ht']
  have hjz (a : L) : z (j a) = α a := by
    simpa only [one_mul, h0, zero_add, map_one, Module.End.one_apply] using step 1 a
  refine ⟨⟨z, h0⟩, hjz, fun a => Subtype.ext (funext fun x => ?_)⟩
  change z (x * j a) - M.ρ x (z (j a)) = z x
  rw [step, hjz, add_sub_cancel_right]

end Functions

section HNN

variable {n : ℕ} {A B : Subgroup (FreeGroup (Fin n))} {φ : A ≃* B}
variable {k : Type} [Field k] {M : Rep.{0} k (HNNExtension (FreeGroup (Fin n)) A B φ)}

local notation "V" => FreeGroup (Fin n)
local notation "W" => HNNExtension (FreeGroup (Fin n)) A B φ
local notation "ι" => (HNNExtension.of (φ := φ))
local notation "τ" => (HNNExtension.t (φ := φ))
local notation "I" => IsFreeGroup.Generators A

private theorem make_finite (hA : IsFreeFactor A) : Finite I := by
  classical
  obtain ⟨C, hc⟩ := hA
  let e := MulEquiv.ofBijective (Monoid.Coprod.lift A.subtype C.subtype) hc
  let proj : V →* A := Monoid.Coprod.fst.comp e.symm.toMonoidHom
  have hs : Surjective proj :=
    Monoid.Coprod.fst_surjective.comp e.symm.surjective
  have : Group.FG A := Group.fg_of_surjective hs
  have : Finite (A →* Multiplicative (ZMod 2)) := finite_homs
  let f (i : I) := IsFreeGroup.lift (G := A)
    (fun j => Multiplicative.ofAdd (if j = i then (1 : ZMod 2) else 0))
  refine Finite.of_injective f ?_
  intro i j he
  by_contra hne
  have h := DFunLike.congr_fun he (IsFreeGroup.of i)
  simp [f, hne] at h

private theorem generates : Subgroup.closure (Set.range (IsFreeGroup.of : I → A)) = ⊤ := by
  let K := Subgroup.closure (Set.range (IsFreeGroup.of : I → A))
  let lift : A →* K := IsFreeGroup.lift
    (fun i => ⟨IsFreeGroup.of i, Subgroup.subset_closure ⟨i,rfl⟩⟩)
  have e : K.subtype.comp lift = MonoidHom.id A := by
    apply IsFreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply]
    unfold lift
    rw [IsFreeGroup.lift_of]
    rfl
  apply (Subgroup.eq_top_iff' K).mpr
  intro a
  have h : (lift a).val = a := DFunLike.congr_fun e a
  exact h ▸ (lift a).property

/-- Coordinates of a chosen lift of the vertex group and stable letter. -/
private def Realizes (c : cocycles₂ M) (δ : I → M) : Prop :=
  ∃ (d : V → M) (z : M),
    (∀ u v, d (u * v) = d u + M.ρ (ι u) (d v) - c (ι u, ι v)) ∧
    ∀ i, discrepancy c d z (IsFreeGroup.of i) = δ i

private theorem fixed_crossed (z : normalized M)
    (hz : ∀ a : A, shift M (ι (φ a)) z = z) :
    ∃ D : W → normalized M, (∀ g h, D (g * h) = D g + shift M g (D h)) ∧
      (∀ v : V, D (ι v) = 0) ∧ D τ = z := by
  let E := SemidirectProduct (Multiplicative (normalized M)) W (shiftAction M)
  let f : V →* E := SemidirectProduct.inr.comp ι
  let t : E := ⟨Multiplicative.ofAdd z, τ⟩
  have ht (a : A) : t * f a = f (φ a) * t := by
    refine SemidirectProduct.ext ?_ (HNNExtension.t_mul_of (φ := φ) a)
    change Multiplicative.ofAdd z * shiftAction M τ 1 =
      1 * Multiplicative.ofAdd (shift M (ι (φ a)) z)
    rw [map_one, mul_one, one_mul, hz]
  let F : W →* E := HNNExtension.lift f t ht
  have right (g : W) : (F g).right = g := by
    have he : SemidirectProduct.rightHom.comp F = MonoidHom.id W := by
      apply HNNExtension.hom_ext
      · apply DFunLike.ext
        intro v
        change (HNNExtension.lift f t ht (ι v)).right = ι v
        rw [HNNExtension.lift_of]
        rfl
      · change (HNNExtension.lift f t ht τ).right = τ
        rw [HNNExtension.lift_t]
    exact DFunLike.congr_fun he g
  refine ⟨fun g => (F g).left.toAdd, ?_, ?_, ?_⟩
  · intro g h
    dsimp only
    rw [map_mul F, SemidirectProduct.mul_left, right]
    rfl
  · intro v
    change (HNNExtension.lift f t ht (ι v)).left.toAdd = 0
    rw [HNNExtension.lift_of]
    rfl
  · change (HNNExtension.lift f t ht τ).left.toAdd = z
    rw [HNNExtension.lift_t]
    rfl

private theorem realize (δ : I → M) : ∃ c : cocycles₂ M, Realizes c δ := by
  let j : A →* W := (ι).comp (B.subtype.comp φ.toMonoidHom)
  have hj : Injective j := (HNNExtension.of_injective (φ := φ)).comp
    (B.subtype_injective.comp φ.injective)
  obtain ⟨α, ha, hgen⟩ := prescribe (M := M) j δ
  obtain ⟨z, hz, hfix⟩ := potential M j hj α ha
  obtain ⟨D, hD, hv, ht⟩ := fixed_crossed (φ := φ) z hfix
  let c : W × W → M := fun p => (D p.2).val p.1
  have hc : c ∈ cocycles₂ M := by
    apply (mem_cocycles₂_def c).mpr
    intro g h l
    dsimp only [c]
    rw [hD h l]
    change M.ρ g ((D l).val h) - (D l).val (g * h) +
      ((D h).val g + ((D l).val (g * h) - M.ρ g ((D l).val h))) - (D h).val g = 0
    abel
  refine ⟨⟨c, hc⟩, (fun _ => 0), 0, ?_, ?_⟩
  · intro u v
    change 0 = 0 + M.ρ (ι u) 0 - (D (ι v)).val (ι u)
    rw [hv, map_zero, zero_add, zero_sub]
    exact neg_zero.symm
  · intro i
    let a : A := IsFreeGroup.of i
    change 0 + M.ρ τ 0 - (D (ι a)).val τ -
      (0 + M.ρ (j a) 0 - (D τ).val (j a)) = δ i
    rw [hv, ht, hz, hgen, map_zero, map_zero]
    change (0 : M) + 0 - 0 - (0 + 0 - δ i) = δ i
    abel

private theorem Realizes.sub {c c' : cocycles₂ M} {δ δ' : I → M}
    (h : Realizes c δ) (h' : Realizes c' δ') : Realizes (c - c') (δ - δ') := by
  obtain ⟨d, z, hd, hz⟩ := h
  obtain ⟨e, w, he, hw⟩ := h'
  refine ⟨d - e, z - w, ?_, ?_⟩
  · intro u v
    change d (u * v) - e (u * v) = d u - e u + M.ρ (ι u) (d v - e v) -
      (c (ι u,ι v) - c' (ι u,ι v))
    rw [hd, he, map_sub]
    abel
  · intro i
    rw [Pi.sub_apply, ← hz, ← hw]
    unfold discrepancy
    simp only [Pi.sub_apply, map_sub, show ∀ g, (c - c') g = c g - c' g from fun _ => rfl]
    abel

private theorem Realizes.map {N : Rep.{0} k W} (q : M ⟶ N) {c : cocycles₂ M} {δ : I → M}
    (h : Realizes c δ) :
    Realizes (mapCocycles₂ (MonoidHom.id W) q c) (fun i => q.hom (δ i)) := by
  obtain ⟨d,z,hd,hz⟩ := h
  refine ⟨fun v => q.hom (d v), q.hom z, ?_, ?_⟩
  · intro u v
    dsimp only
    rw [hd, map_sub, map_add, Rep.hom_comm_apply]
    rfl
  · intro i
    dsimp only
    rw [← hz]
    unfold discrepancy
    simp only [map_sub, map_add, Rep.hom_comm_apply]
    rfl

private theorem Realizes.zero_class {c : cocycles₂ M} (h : Realizes c 0) :
    H2π M c = 0 := by
  obtain ⟨d, z, hd, hz⟩ := h
  obtain ⟨D,hD,_,_⟩ := glue c IsFreeGroup.of generates d z hd hz
  apply (H2π_eq_zero_iff c).mpr
  refine ⟨D, ?_⟩
  funext g
  change (d₁₂ M).hom D g = c g
  rw [d₁₂_hom_apply, hD]
  change _ = c (g.1,g.2)
  abel

private theorem Realizes.eq_class {c c' : cocycles₂ M} {δ : I → M}
    (h : Realizes c δ) (h' : Realizes c' δ) : H2π M c = H2π M c' := by
  have ha := h.sub h'
  rw [sub_self] at ha
  have hb := ha.zero_class
  rw [map_sub, sub_eq_zero] at hb
  exact hb

/-- The value on edge coordinates of a functional on second cohomology. -/
private def evaluate {P : Type*} [AddCommGroup P] [Module k P]
    (f : groupCohomology M 2 →ₗ[k] P) (δ : I → M) : P :=
  f (H2π M (realize (M := M) δ).choose)

private theorem eval_at {P : Type*} [AddCommGroup P] [Module k P]
    (f : groupCohomology M 2 →ₗ[k] P) {c : cocycles₂ M} {δ : I → M}
    (h : Realizes c δ) : evaluate f δ = f (H2π M c) :=
  congrArg f ((realize δ).choose_spec.eq_class h)

private def valueMap {P : Type*} [AddCommGroup P] [Module k P]
    (f : groupCohomology M 2 →ₗ[k] P) : (I → M) →+ P :=
  AddMonoidHom.mk' (evaluate f) (by
    have hsub (x y : I → M) : evaluate f (x - y) = evaluate f x - evaluate f y := by
      obtain ⟨c, hx⟩ := realize x
      obtain ⟨c', hy⟩ := realize y
      rw [eval_at f (hx.sub hy), eval_at f hx, eval_at f hy, map_sub, map_sub]
    intro x y
    exact sub_eq_iff_eq_add.mp (by rw [← hsub, add_sub_cancel_right]))

/-- When the class dies after applying a coefficient quotient, choose
lifts with every discrepancy in the kernel of that quotient. -/
private theorem lift_correction {N : Rep.{0} k W} (q : M ⟶ N)
    (hq : Surjective q.hom) (c : cocycles₂ M)
    (hc : H2π N (mapCocycles₂ (MonoidHom.id W) q c) = 0) :
    ∃ δ, Realizes c δ ∧ ∀ i, q.hom (δ i) = 0 := by
  obtain ⟨D, hD⟩ := (H2π_eq_zero_iff _).mp hc
  have he (g h : W) : D (g * h) = D g + N.ρ g (D h) - q.hom (c (g,h)) := by
    have hg := congrFun hD (g,h)
    change (d₁₂ N).hom D (g,h) = q.hom (c (g,h)) at hg
    rw [← hg, d₁₂_hom_apply]
    dsimp only
    abel
  choose xs hxs using fun i : Fin n => hq (D (ι (FreeGroup.of i)))
  obtain ⟨z, hz⟩ := hq (D τ)
  obtain ⟨d, hd, gen⟩ := vertex_exists c xs
  let diff (v : V) := q.hom (d v) - D (ι v)
  have add (u v : V) : diff (u * v) = diff u + N.ρ (ι u) (diff v) := by
    unfold diff
    rw [hd, map_mul ι, he, map_sub, map_add, Rep.hom_comm_apply, map_sub]
    abel
  have zero : diff 1 = 0 := by
    have h1 := add 1 1
    simpa only [one_mul, map_one, Module.End.one_apply, left_eq_add] using h1
  have agree (v : V) : q.hom (d v) = D (ι v) := by
    suffices diff v = 0 from sub_eq_zero.mp this
    induction v using FreeGroup.induction_on with
    | one => exact zero
    | of i => unfold diff; rw [gen, hxs, sub_self]
    | inv_of i hi =>
      have ht := add (FreeGroup.of i)⁻¹ (FreeGroup.of i)
      rw [inv_mul_cancel, zero, hi, map_zero, add_zero] at ht
      exact ht.symm
    | mul u v hu hv => rw [add, hu, hv, map_zero, add_zero]
  refine ⟨fun i => discrepancy c d z (IsFreeGroup.of i), ⟨d, z, hd, fun _ => rfl⟩, ?_⟩
  intro i
  dsimp only
  unfold discrepancy
  simp only [map_sub, map_add, Rep.hom_comm_apply, agree, hz]
  rw [← he, ← he, HNNExtension.t_mul_of, sub_self]

end HNN

section Quotient

variable {G : Type} [Group G] (k : Type) [Field k] (N : Subgroup G)

local notation "R" => Rep.leftRegular k G
local notation "Q" => Rep.ofMulAction k G (G ⧸ N)

private def projection : R ⟶ Q :=
  Rep.leftRegularHom Q (MonoidAlgebra.single (↑(1 : G) : G ⧸ N) 1)

private def rightAction (w : G) : R ⟶ R :=
  Rep.leftRegularHom R (MonoidAlgebra.single w⁻¹ 1)

private theorem regular_single {X : Type} [MulAction G X] (x : X) (g : G) (r : k) :
    (Rep.leftRegularHom (Rep.ofMulAction k G X) (MonoidAlgebra.single x 1)).hom
      (MonoidAlgebra.single g r) = MonoidAlgebra.single (g • x) r := by
  rw [Rep.leftRegularHom_hom_single]
  change r • Representation.ofMulAction k G X g (MonoidAlgebra.single x 1) = _
  rw [Representation.ofMulAction_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private theorem projection_single (g : G) (r : k) :
    (projection k N).hom (MonoidAlgebra.single g r) =
      MonoidAlgebra.single (↑g : G ⧸ N) r := by
  rw [projection, regular_single]
  change MonoidAlgebra.single (↑(g * 1) : G ⧸ N) r = _
  rw [mul_one]

private theorem projection_surj : Surjective (projection k N).hom := by
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | single x r =>
    refine ⟨MonoidAlgebra.single x.out r, ?_⟩
    rw [projection_single, QuotientGroup.out_eq']

private theorem quotient_finite [N.FiniteIndex] [Finite k] : Module.Finite k Q := by
  have : Finite (MonoidAlgebra k (G ⧸ N)) :=
    Finite.of_injective (fun x : MonoidAlgebra k (G ⧸ N) => (x.coeff : (G ⧸ N) → k))
      (DFunLike.coe_injective.comp MonoidAlgebra.coeff_injective)
  exact Module.Finite.of_finite

private theorem descent {J : Type} [Finite J] {P : Type*} [AddCommGroup P]
    (L : (J → R) →+ P)
    (inv : ∀ w ∈ N, ∀ d : J → R, L (fun i => (rightAction k w).hom (d i)) = L d)
    (δ : J → R) (hq : ∀ i, (projection k N).hom (δ i) = 0) : L δ = 0 := by
  classical
  let := Fintype.ofFinite J
  let sec : Q →ₗ[k] R := MonoidAlgebra.mapDomainLinearMap k k (fun a : G ⧸ N => a.out)
  have coord (i : J) (x : R) :
      L (Pi.single i x) = L (Pi.single i (sec ((projection k N).hom x))) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy =>
      rw [map_add (projection k N).hom, map_add sec, Pi.single_add, Pi.single_add,
        map_add L, map_add L, hx, hy]
    | single g r =>
      let u := (↑g : G ⧸ N).out
      let w := u⁻¹ * g
      have hw : w ∈ N := QuotientGroup.eq.mp (QuotientGroup.out_eq' (↑g : G ⧸ N))
      rw [projection_single]
      have hs : sec (MonoidAlgebra.single (↑g : G ⧸ N) r) = MonoidAlgebra.single u r :=
        MonoidAlgebra.mapDomain_single
      rw [hs, ← inv w hw]
      apply congrArg L
      funext j
      by_cases hji : j = i
      · subst j
        rw [Pi.single_eq_same, Pi.single_eq_same, rightAction, regular_single]
        change MonoidAlgebra.single (g * (u⁻¹ * g)⁻¹) r = _
        rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
      · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, map_zero]
  rw [← Finset.univ_sum_single δ, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [coord, hq, map_zero, Pi.single_zero, map_zero]

end Quotient

end EdgeDetection

open EdgeDetection groupCohomology

/-- The nonzero finite image provided by Propositions 7.1 and 8.1 suffices
to detect top cohomology. Right multiplication by the inverse gives the left
action in §7. We use the finite permutation module on cosets of the kernel
of the detecting representation. -/
theorem sec9_finite_detection_proof {n : ℕ} {A B : Subgroup (FreeGroup (Fin n))} (φ : A ≃* B)
    (hA : IsFreeFactor A) (p : ℕ) [Fact p.Prime] :
    let W := HNNExtension (FreeGroup (Fin n)) A B φ
    let R := Rep.leftRegular (ZMod p) W
    (∃ (P : Rep (ZMod p) W) (_ : Module.Finite (ZMod p) P)
        (z : groupCohomology R 2) (f : groupCohomology R 2 →ₗ[ZMod p] P),
      f z ≠ 0 ∧ ∀ (w : W) (d : groupCohomology R 2),
        f (groupCohomology.map (MonoidHom.id W)
          (Rep.leftRegularHom R (MonoidAlgebra.single w⁻¹ 1)) 2 d) = P.ρ w (f d)) →
    ∃ M : Rep (ZMod p) W, Module.Finite (ZMod p) M ∧ Nontrivial (groupCohomology M 2) := by
  intro W R h
  obtain ⟨P, hP, z, f, hz, hf⟩ := h
  have : Finite P := Module.finite_of_finite (ZMod p)
  have : Finite (P →ₗ[ZMod p] P) :=
    Finite.of_injective (fun F : P →ₗ[ZMod p] P => (F : P → P)) DFunLike.coe_injective
  have : Finite ((P →ₗ[ZMod p] P)ˣ) :=
    Finite.of_injective Units.val Units.val_injective
  let N := P.ρ.asGroupHom.ker
  have : N.FiniteIndex := Subgroup.finiteIndex_ker P.ρ.asGroupHom
  let q := projection (ZMod p) N
  have : Finite (IsFreeGroup.Generators A) := make_finite hA
  refine ⟨Rep.ofMulAction (ZMod p) W (W ⧸ N), quotient_finite (ZMod p) N, ?_⟩
  by_contra! hs
  apply hz
  clear hz
  induction z using H2_induction_on with
  | h c =>
    have zero : H2π _ (mapCocycles₂ (MonoidHom.id W) q c) = 0 := Subsingleton.elim _ _
    obtain ⟨δ, hδ, hq⟩ := lift_correction (φ := φ) q (projection_surj (ZMod p) N) c zero
    rw [← eval_at f hδ]
    change valueMap (φ := φ) f δ = 0
    refine descent (ZMod p) N (valueMap (φ := φ) f) ?_ δ hq
    intro w hw d
    obtain ⟨c', hd⟩ := realize (φ := φ) (M := R) d
    change evaluate f _ = evaluate f d
    rw [eval_at f (hd.map (rightAction (ZMod p) w)), eval_at f hd,
      ← H2π_comp_map_apply]
    have ht : P.ρ w = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hw)
    exact (hf w (H2π R c')).trans (by rw [ht, Module.End.one_apply])

end PRF
