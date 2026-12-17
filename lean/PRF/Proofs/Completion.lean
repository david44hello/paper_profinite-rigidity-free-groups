-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PRF.Defs
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Data.Fintype.Shrink

/-!
# §2: finitely generated groups with the same finite quotients have isomorphic completions

Proof of `sec2_completion_iso`. For `n : ℕ` let `lvl G n` be the intersection of the kernels of
all homomorphisms `G → Perm (Fin k)`, `k ≤ n`. For finitely generated `G` there are finitely many
such homomorphisms, so `lvl G n` is a finite-index normal subgroup; every normal subgroup of
index `k` contains `lvl G k` (Cayley), and `lvl G` is antitone, so `lvl G` is cofinal.

Every homomorphism `σ : G → H ⧸ lvl H n` kills `lvl G n` (each test map of `H` factors through
`H ⧸ lvl H n`). Hence a surjection `G ↠ H ⧸ lvl H n` (which exists since `G` and `H` have the same
finite quotients) induces a surjection `G ⧸ lvl G n ↠ H ⧸ lvl H n`, and by symmetry the two
finite groups have the same order, so it is an isomorphism. The sets of surjections
`G ↠ H ⧸ lvl H n` form an inverse system of finite nonempty sets; a compatible family (König)
gives compatible isomorphisms `G ⧸ lvl G n ≃* H ⧸ lvl H n`, which induce mutually inverse
continuous homomorphisms between the profinite completions.
-/

@[expose] public section

namespace PRF

universe u

open CategoryTheory

namespace CompletionIso

variable {G H : Type u} [Group G] [Group H]

/-! ### Finite-level facts -/

/-- A finitely generated group has finitely many homomorphisms to a finite group. -/
theorem finite_hom [Group.FG G] (Q : Type*) [Group Q] [Finite Q] : Finite (G →* Q) := by
  obtain ⟨-, S, -, hS⟩ := Group.fg_iff'.1 (inferInstance : Group.FG G)
  refine Finite.of_injective (fun f : G →* Q => fun s : (S : Set G) => f s) ?_
  intro f g hfg
  exact MonoidHom.eq_of_eqOn_dense hS fun x hx => congrFun hfg ⟨x, hx⟩

/-- Test homomorphisms at level `n`: homomorphisms `G → Perm (Fin k)` with `k ≤ n`. -/
abbrev Tests (G : Type u) [Group G] (n : ℕ) : Type u :=
  Σ k : Fin (n + 1), G →* Equiv.Perm (Fin k)

/-- `lvl G n`: the intersection of the kernels of all test homomorphisms at level `n`. -/
def lvl (G : Type u) [Group G] (n : ℕ) : Subgroup G :=
  ⨅ p : Tests G n, p.2.ker

instance lvl_normal (n : ℕ) : (lvl G n).Normal :=
  Subgroup.normal_iInf_normal fun p => p.2.normal_ker

instance lvl_finiteIndex [Group.FG G] (n : ℕ) : (lvl G n).FiniteIndex := by
  have : ∀ k : Fin (n + 1), Finite (G →* Equiv.Perm (Fin k)) := fun k => finite_hom _
  exact Subgroup.finiteIndex_iInf fun p => inferInstance

theorem lvl_anti {m n : ℕ} (h : m ≤ n) : lvl G n ≤ lvl G m := by
  intro x hx
  rw [lvl, Subgroup.mem_iInf] at hx ⊢
  rintro ⟨k, f⟩
  exact hx ⟨Fin.castLE (by omega) k, f⟩

/-- Cofinality (Cayley): a normal subgroup of index `k` contains `lvl G k`. -/
theorem lvl_le (K : Subgroup G) [K.Normal] [K.FiniteIndex] : lvl G K.index ≤ K := by
  let e : G ⧸ K ≃ Fin K.index := (Finite.equivFin (G ⧸ K)).trans (finCongr K.index_eq_card.symm)
  let f : G →* Equiv.Perm (Fin K.index) := e.permCongrHom.toMonoidHom.comp
    ((MulAction.toPermHom (G ⧸ K) (G ⧸ K)).comp (QuotientGroup.mk' K))
  intro x hx
  have hfx : x ∈ f.ker := (Subgroup.mem_iInf.1 hx) ⟨Fin.last _, f⟩
  rw [MonoidHom.mem_ker] at hfx
  have h1 : MulAction.toPermHom (G ⧸ K) (G ⧸ K) (QuotientGroup.mk' K x) = 1 :=
    (map_eq_one_iff _ e.permCongrHom.injective).1 hfx
  have h2 := Equiv.congr_fun h1 1
  simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, smul_eq_mul, mul_one,
    Equiv.Perm.coe_one, id_eq, QuotientGroup.mk'_apply] at h2
  exact (QuotientGroup.eq_one_iff x).1 h2

/-- Key lemma: every homomorphism `G → H ⧸ lvl H n` kills `lvl G n`. -/
theorem lvl_le_ker (n : ℕ) (σ : G →* H ⧸ lvl H n) : lvl G n ≤ σ.ker := by
  intro x hx
  rw [MonoidHom.mem_ker]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (σ x)
  rw [← hh, QuotientGroup.eq_one_iff, lvl, Subgroup.mem_iInf]
  rintro ⟨k, f⟩
  have hle : lvl H n ≤ f.ker := iInf_le (fun p : Tests H n => p.2.ker) ⟨k, f⟩
  have h2 : x ∈ ((QuotientGroup.lift (lvl H n) f hle).comp σ).ker :=
    (Subgroup.mem_iInf.1 hx) ⟨k, (QuotientGroup.lift (lvl H n) f hle).comp σ⟩
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← hh] at h2
  rw [MonoidHom.mem_ker]
  exact h2

/-- Same finite quotients gives a surjection onto any finite quotient of the other group. -/
theorem exists_surj (h : SameFiniteQuotients G H) (N : Subgroup H) [N.Normal] [Finite (H ⧸ N)] :
    ∃ σ : G →* H ⧸ N, Function.Surjective σ := by
  let m : Shrink.{0} (H ⧸ N) ≃* H ⧸ N := Shrink.mulEquiv
  obtain ⟨f, hf⟩ := (h (Shrink.{0} (H ⧸ N))).2
    ⟨m.symm.toMonoidHom.comp (QuotientGroup.mk' N),
      m.symm.surjective.comp (QuotientGroup.mk'_surjective N)⟩
  exact ⟨m.toMonoidHom.comp f, m.surjective.comp hf⟩

theorem sfq_symm (h : SameFiniteQuotients G H) : SameFiniteQuotients H G :=
  fun Q _ _ => (h Q).symm

theorem card_le [Group.FG G] [Group.FG H] (h : SameFiniteQuotients G H) (n : ℕ) :
    Nat.card (H ⧸ lvl H n) ≤ Nat.card (G ⧸ lvl G n) := by
  obtain ⟨σ, hσ⟩ := exists_surj h (lvl H n)
  refine Nat.card_le_card_of_surjective (QuotientGroup.lift (lvl G n) σ (lvl_le_ker n σ)) ?_
  intro y
  obtain ⟨g, rfl⟩ := hσ y
  exact ⟨QuotientGroup.mk g, rfl⟩

/-! ### Identity-induced maps between quotients -/

/-- The map `G ⧸ K → G ⧸ L` induced by the identity, for `K ≤ L`. -/
abbrev mapId {K L : Subgroup G} [K.Normal] [L.Normal] (h : K ≤ L) : G ⧸ K →* G ⧸ L :=
  QuotientGroup.map K L (MonoidHom.id G) h

theorem mapId_mk {K L : Subgroup G} [K.Normal] [L.Normal] (h : K ≤ L) (g : G) :
    mapId h (g : G ⧸ K) = (g : G ⧸ L) := rfl

theorem mapId_mapId {K L M : Subgroup G} [K.Normal] [L.Normal] [M.Normal] (h1 : K ≤ L)
    (h2 : L ≤ M) (h3 : K ≤ M) (q : G ⧸ K) : mapId h2 (mapId h1 q) = mapId h3 q := by
  induction q using QuotientGroup.induction_on with
  | H g => rfl

theorem mapId_self {K : Subgroup G} [K.Normal] (h : K ≤ K) (q : G ⧸ K) : mapId h q = q := by
  induction q using QuotientGroup.induction_on with
  | H g => rfl

theorem mapId_surjective {K L : Subgroup G} [K.Normal] [L.Normal] (h : K ≤ L) :
    Function.Surjective (mapId h) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H g => exact ⟨g, rfl⟩

/-! ### König: a compatible family of surjections -/

/-- Surjections `G₀ ↠ H₀ ⧸ lvl H₀ n`. -/
abbrev Surj (G₀ H₀ : Type u) [Group G₀] [Group H₀] (n : ℕ) : Type u :=
  {σ : G₀ →* H₀ ⧸ lvl H₀ n // Function.Surjective σ}

/-- Restriction of surjections from level `n + 1` to level `n`. -/
def step (G₀ H₀ : Type u) [Group G₀] [Group H₀] (n : ℕ) : Surj G₀ H₀ (n + 1) ⟶ Surj G₀ H₀ n :=
  TypeCat.ofHom fun σ =>
    ⟨(mapId (lvl_anti (G := H₀) (Nat.le_add_right n 1))).comp σ.1,
      (mapId_surjective (lvl_anti (G := H₀) (Nat.le_add_right n 1))).comp σ.2⟩

/-- Compatibility for consecutive levels propagates to all pairs of levels. -/
theorem compat_of_succ (σ : ∀ n, G →* H ⧸ lvl H n)
    (hσ : ∀ n g, mapId (lvl_anti (G := H) (Nat.le_add_right n 1)) (σ (n + 1) g) = σ n g) :
    ∀ m n (hmn : m ≤ n) (g : G), mapId (lvl_anti (G := H) hmn) (σ n g) = σ m g := by
  intro m n hmn g
  induction n, hmn using Nat.le_induction with
  | base => exact mapId_self _ _
  | succ n hmn ih =>
    rw [← mapId_mapId (lvl_anti (G := H) (Nat.le_add_right n 1)) (lvl_anti (G := H) hmn), hσ n g,
      ih]

theorem exists_compat [Group.FG G] [Group.FG H] (h : SameFiniteQuotients G H) :
    ∃ σ : ∀ n, G →* H ⧸ lvl H n, (∀ n, Function.Surjective (σ n)) ∧
      ∀ m n (hmn : m ≤ n) (g : G), mapId (lvl_anti (G := H) hmn) (σ n g) = σ m g := by
  let F : ℕᵒᵖ ⥤ Type u := Functor.ofOpSequence (step G H)
  have hfin : ∀ n : ℕᵒᵖ, Finite (F.obj n) := fun n => by
    have := finite_hom (G := G) (H ⧸ lvl H n.unop)
    exact (Subtype.finite : Finite (Surj G H n.unop))
  have hne : ∀ n : ℕᵒᵖ, Nonempty (F.obj n) := fun n => by
    obtain ⟨σ, hσ⟩ := exists_surj h (lvl H n.unop)
    exact ⟨(⟨σ, hσ⟩ : Surj G H n.unop)⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  let τ : ∀ n, Surj G H n := fun n => s (Opposite.op n)
  refine ⟨fun n => (τ n).1, fun n => (τ n).2, compat_of_succ _ ?_⟩
  intro n g
  have h1 := hs (homOfLE (Nat.le_add_right n 1)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h1
  have h2 := congrArg (fun ρ : Surj G H n => ρ.1 g) h1
  simp only at h2
  exact h2

/-! ### Compatible isomorphisms of the cofinal finite quotients -/

/-- Compatibility of a family of isomorphisms `G ⧸ lvl G n ≃* H ⧸ lvl H n` with restriction. -/
def Compat (e : ∀ n, G ⧸ lvl G n ≃* H ⧸ lvl H n) : Prop :=
  ∀ m n (hmn : m ≤ n) (q : G ⧸ lvl G n),
    mapId (lvl_anti (G := H) hmn) (e n q) = e m (mapId (lvl_anti (G := G) hmn) q)

theorem Compat.symm {e : ∀ n, G ⧸ lvl G n ≃* H ⧸ lvl H n} (hc : Compat e) :
    Compat fun n => (e n).symm := by
  intro m n hmn q
  apply (e m).injective
  rw [MulEquiv.apply_symm_apply, ← hc m n hmn, MulEquiv.apply_symm_apply]

theorem exists_compatIso [Group.FG G] [Group.FG H] (h : SameFiniteQuotients G H) :
    ∃ e : ∀ n, G ⧸ lvl G n ≃* H ⧸ lvl H n, Compat e := by
  obtain ⟨σ, hσs, hσc⟩ := exists_compat h
  have hbij : ∀ n, Function.Bijective
      (QuotientGroup.lift (lvl G n) (σ n) (lvl_le_ker n (σ n))) := fun n => by
    refine Function.Surjective.bijective_of_nat_card_le ?_ (card_le (sfq_symm h) n)
    intro y
    obtain ⟨g, rfl⟩ := hσs n y
    exact ⟨g, rfl⟩
  refine ⟨fun n => MulEquiv.ofBijective _ (hbij n), ?_⟩
  intro m n hmn q
  induction q using QuotientGroup.induction_on with
  | H g => exact hσc m n hmn g

/-! ### The profinite completion as compatible families -/

/-- The underlying group of compatible families of the profinite completion of `G`. -/
abbrev Comp (G : Type u) [Group G] : Type u :=
  ProfiniteGrp.limitConePtAux (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of G))

/-- The coordinate of a compatible family at `K`. -/
def coord (x : Comp G) (K : FiniteIndexNormalSubgroup G) : G ⧸ K.toSubgroup := x.1 K

theorem coord_compat (x : Comp G) {K L : FiniteIndexNormalSubgroup G} (h : K ≤ L) :
    mapId (fun _ hg => h hg : K.toSubgroup ≤ L.toSubgroup) (coord x K) = coord x L :=
  x.2 (homOfLE h)

/-- The compatible family with coordinates `f`. -/
def mkElem (f : ∀ K : FiniteIndexNormalSubgroup H, H ⧸ K.toSubgroup)
    (hf : ∀ K L : FiniteIndexNormalSubgroup H, ∀ h : K.toSubgroup ≤ L.toSubgroup,
      mapId h (f K) = f L) : Comp H :=
  ⟨f, fun K L π => hf K L fun _ hg => leOfHom π hg⟩

theorem coord_mkElem (f : ∀ K : FiniteIndexNormalSubgroup H, H ⧸ K.toSubgroup) (hf)
    (K : FiniteIndexNormalSubgroup H) : coord (mkElem f hf) K = f K := rfl

theorem comp_ext {x y : Comp G} (h : ∀ K, coord x K = coord y K) : x = y :=
  Subtype.ext (funext h)

theorem coord_mul (x y : Comp G) (K : FiniteIndexNormalSubgroup G) :
    coord (x * y) K = coord x K * coord y K := rfl

/-! ### The induced map of completions -/

section Map

variable [Group.FG G] [Group.FG H]

/-- `lvl G n` as a finite-index normal subgroup. -/
def lvlF (G : Type u) [Group G] [Group.FG G] (n : ℕ) : FiniteIndexNormalSubgroup G :=
  { toSubgroup := lvl G n }

/-- The coordinate of a compatible family at level `n`. -/
abbrev coordL (x : Comp G) (n : ℕ) : G ⧸ lvl G n := coord x (lvlF G n)

theorem coordL_compat (x : Comp G) {m n : ℕ} (h : m ≤ n) :
    mapId (lvl_anti (G := G) h) (coordL x n) = coordL x m :=
  coord_compat x (K := lvlF G n) (L := lvlF G m) (lvl_anti h)

theorem coordL_le (x : Comp G) (K : FiniteIndexNormalSubgroup G) :
    mapId (lvl_le K.toSubgroup) (coordL x K.toSubgroup.index) = coord x K :=
  coord_compat x (K := lvlF G _) (L := K) (lvl_le K.toSubgroup)

/-- Any function of a single level coordinate is continuous (the coordinate spaces are
discrete). -/
theorem continuous_of_coordL {Y : Type*} [TopologicalSpace Y] (n : ℕ) (F : G ⧸ lvl G n → Y) :
    Continuous fun x : Comp G => F (coordL x n) := by
  have hc : Continuous fun x : Comp G => x.1 (lvlF G n) :=
    (continuous_apply _).comp continuous_subtype_val
  have : DiscreteTopology
      ((ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of G)).obj (lvlF G n)) := ⟨rfl⟩
  exact (continuous_of_discreteTopology
    (α := (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of G)).obj (lvlF G n))
    (f := F)).comp hc

variable (e : ∀ n, G ⧸ lvl G n ≃* H ⧸ lvl H n)

/-- The coordinate at `K` of the image of `x`, computed at level `n`. -/
def val (x : Comp G) (n : ℕ) (K : FiniteIndexNormalSubgroup H) (h : lvl H n ≤ K.toSubgroup) :
    H ⧸ K.toSubgroup :=
  mapId h (e n (coordL x n))

omit [Group.FG H] in
theorem val_indep (hc : Compat e) (x : Comp G) (K : FiniteIndexNormalSubgroup H) {m n : ℕ}
    (hm : lvl H m ≤ K.toSubgroup) (hn : lvl H n ≤ K.toSubgroup) :
    val e x m K hm = val e x n K hn := by
  wlog hmn : m ≤ n generalizing m n
  · exact (this hn hm (le_of_not_ge hmn)).symm
  unfold val
  rw [← mapId_mapId (lvl_anti (G := H) hmn) hm hn, hc m n hmn, coordL_compat x hmn]

/-- The map of completions induced by compatible isomorphisms `e`. -/
noncomputable def phi (hc : Compat e) (x : Comp G) : Comp H :=
  mkElem (fun K => val e x K.toSubgroup.index K (lvl_le K.toSubgroup)) (by
    intro K L hKL
    unfold val
    rw [mapId_mapId _ hKL (le_trans (lvl_le K.toSubgroup) hKL)]
    exact val_indep e hc x L _ _)

omit [Group.FG H] in
theorem coord_phi (hc : Compat e) (x : Comp G) (K : FiniteIndexNormalSubgroup H) (n : ℕ)
    (h : lvl H n ≤ K.toSubgroup) : coord (phi e hc x) K = val e x n K h :=
  val_indep e hc x K _ _

omit [Group.FG H] in
theorem phi_mul (hc : Compat e) (x y : Comp G) :
    phi e hc (x * y) = phi e hc x * phi e hc y := by
  apply comp_ext
  intro K
  rw [coord_mul]
  show mapId _ (e _ (coordL x _ * coordL y _)) =
    mapId _ (e _ (coordL x _)) * mapId _ (e _ (coordL y _))
  rw [map_mul, map_mul]

omit [Group.FG H] in
theorem phi_continuous (hc : Compat e) : Continuous (phi e hc) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro K
  exact continuous_of_coordL (Y := (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of H)).obj K)
    K.toSubgroup.index fun q =>
      show ↑((ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of H)).obj K) from
        mapId (lvl_le K.toSubgroup) (e _ q)

theorem coordL_phi (hc : Compat e) (x : Comp G) (n : ℕ) :
    coordL (phi e hc x) n = e n (coordL x n) := by
  rw [coordL, coord_phi e hc x (lvlF H n) n le_rfl]
  exact mapId_self _ _

theorem phi_symm_phi (hc : Compat e) (x : Comp G) :
    phi (fun n => (e n).symm) hc.symm (phi e hc x) = x := by
  apply comp_ext
  intro L
  rw [coord_phi _ hc.symm _ L L.toSubgroup.index (lvl_le L.toSubgroup)]
  show mapId _ ((e _).symm (coordL (phi e hc x) _)) = _
  rw [coordL_phi, MulEquiv.symm_apply_apply]
  exact coordL_le x L

/-- The continuous isomorphism of completions induced by compatible isomorphisms `e`. -/
noncomputable def compEquiv (hc : Compat e) : Comp G ≃ₜ* Comp H where
  toFun := phi e hc
  invFun := phi (fun n => (e n).symm) hc.symm
  left_inv := phi_symm_phi e hc
  right_inv := phi_symm_phi (fun n => (e n).symm) hc.symm
  map_mul' := phi_mul e hc
  continuous_toFun := phi_continuous e hc
  continuous_invFun := phi_continuous _ hc.symm

end Map

end CompletionIso

open CompletionIso in
/-- §2: "We can use the equivalent assumption `Ĝ ≃ F̂_r`": finitely generated groups with the
same finite quotients have isomorphic profinite completions. -/
theorem sec2_completion_iso_proof {G H : Type u} [Group G] [Group H] [Group.FG G] [Group.FG H]
    (h : SameFiniteQuotients G H) :
    Nonempty (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≅
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H)) := by
  obtain ⟨e, hc⟩ := exists_compatIso h
  exact ⟨ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso (compEquiv e hc)⟩

end PRF
