module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.ClosedTriad
public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.CubeClasses
public import TopComb.EquivariantHomotopy.Suspension.RepresentationComplex
public import TopComb.GCW.RelSubcomplex
public import TopComb.GCW.Subcomplex
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Disk

/-!
# Excision for relative equivariant homotopy sets

Let the `G`-space `X` be the union of invariant subsets `X₁`, `X₂` such that `(X₁, X₁ ∩ X₂)` and
`(X₂, X₁ ∩ X₂)` are relative `G`-complexes, and let `a₀ ∈ X₁ ∩ X₂` be a fixed point of the finite
group `G`. Suppose that for all subgroups `H` and all base points in `X₁^H ∩ X₂^H`

* `π_i(X₁^H, X₁^H ∩ X₂^H) = 0` for `0 < i < p_H`, and
* `π_i(X₂^H, X₁^H ∩ X₂^H) = 0` for `0 < i < q_H`.

Then for a representation `V` of `G` the map

`[I ∧ S^V, ∂I ∧ S^V; X₂, X₁ ∩ X₂]⁰_G → [I ∧ S^V, ∂I ∧ S^V; X, X₁]⁰_G`

induced by the inclusion is surjective if `dim V^H + 2 < p_H + q_H` for all `H`, and bijective if
`dim V^H + 3 < p_H + q_H` for all `H` (`TopComb.surjective_coneClasses_excision`,
`TopComb.bijective_coneClasses_excision`). See T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, (2.11), Exercise 8 (p. 111).

The proof uses the `G`-space `P(X, A)` of the paths in `X` from `A` to the base point
(`TopComb.endPathSpace`): the relative homotopy set above is `[S^V, P(X, A)]⁰_G`
(`TopComb.coneClassesEquivPaths`), and on fixed point sets `P(X₂, X₁ ∩ X₂) → P(X, X₁)` is the map
of the theorem of Blakers and Massey.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval TauCeti

universe u v w

namespace TopComb

/-! ### Vanishing relative homotopy groups and lifting of disks -/

/-- If `π_{n+1}(Y, B, b)` is trivial for all `b ∈ B`, then the inclusion `B → Y` has the disk
lifting property in dimension `n + 1`. -/
theorem hasDiskLifting_subtypeVal_of_subsingleton {Y : Type u} [TopologicalSpace Y] {B : Set Y}
    {n : ℕ} (h : ∀ b : B, Subsingleton
      (RelHomotopyGroup (Fin n) ⟨TopPair.ofSubset (X := TopCat.of Y) B, b⟩)) :
    HasDiskLifting (ContinuousMap.subtypeVal B) (n + 1) := by
  intro a b hab
  have hS : ∀ x : CubeDisk (n + 1), (x : Fin (n + 1) → ℝ) ∈ Metric.sphere 0 1 ↔
      x ∈ CubeDisk.boundary (n + 1) := fun x ↦ mem_sphere_zero_iff_norm
  obtain ⟨g, ⟨H⟩, hg⟩ := exists_homotopicRel_range_subset_of_subsingleton (Y := TopCat.of Y) h b
    fun x hx ↦ by
      change b x ∈ B
      rw [hab ⟨x, (hS x).1 hx⟩]
      exact Subtype.coe_prop _
  refine ⟨⟨fun x ↦ ⟨g x, hg ⟨x, rfl⟩⟩, g.continuous.subtype_mk _⟩, fun x ↦ Subtype.ext ?_,
    H.toContinuousMap, H.apply_zero, H.apply_one, fun t x ↦ H.eq_fst t ((hS x).2 x.2)⟩
  exact ((H.apply_one x).symm.trans (H.eq_fst 1 ((hS x).2 x.2))).trans (hab x)

/-! ### Collars in fixed point sets of relative `G`-complexes -/

section Collar

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X}

variable (G) in
/-- The invariant subspace `0 × C ∪ I × D` of the cylinder over `X`. -/
def relBaseCylinder (hC : ∀ (g : G), ∀ x ∈ C, g • x ∈ C) (hD : ∀ (g : G), ∀ x ∈ D, g • x ∈ D) :
    SubMulAction G (GCyl X) where
  carrier := {p | p.1 = 0 ∧ p.2 ∈ C ∨ p.2 ∈ D}
  smul_mem' g _ hp := hp.imp (fun h ↦ ⟨h.1, hC g _ h.2⟩) (hD g _)

/-- **Collars in fixed point sets.** For a relative `G`-complex `(C, D)` and a subgroup `H` the
subset `D^H` of `C^H` has a deformation with a collar. -/
theorem RelGCWComplex.hasCollarDeformation_fixedPoints (K : RelGCWComplex G C D)
    (H : Subgroup G) :
    HasCollarDeformation ((↑) ⁻¹' ((↑) ⁻¹' D : Set (MulAction.fixedPoints H X)) :
      Set ((↑) ⁻¹' C : Set (MulAction.fixedPoints H X))) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨⟨fun p ↦ p.2, by fun_prop⟩, ContinuousMap.const _ 0, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun x ↦ x.2.elim, fun x ↦ x.2.elim⟩
  let Z := relBaseCylinder G (C := C) (D := D) (fun g x hx ↦ K.smul_mem g hx)
    fun g x hx ↦ K.smul_mem_base g hx
  let z : Z := ⟨((0 : I), c), .inl ⟨rfl, hc⟩⟩
  let h : I × X → Z := fun p ↦ if hp : p.1 = 0 ∧ p.2 ∈ C ∨ p.2 ∈ D then ⟨p, hp⟩ else z
  have hh : ∀ p : I × X, (p.1 = 0 ∧ p.2 ∈ C ∨ p.2 ∈ D) → ((h p).1 : I × X) = p := fun p hp ↦
    congrArg Subtype.val (dite_eq_left hp)
  have hD : ∀ p ∈ ({0} ×ˢ C ∪ univ ×ˢ D : Set (I × X)), p.1 = 0 ∧ p.2 ∈ C ∨ p.2 ∈ D :=
    fun p hp ↦ hp.imp id And.right
  have hg : ∀ (g : G) t x, (t = 0 ∧ x ∈ C ∨ x ∈ D) → h (t, g • x) = g • h (t, x) :=
    fun g t x hp ↦ by
      have hp' : t = 0 ∧ g • x ∈ C ∨ g • x ∈ D :=
        hp.imp (fun h1 ↦ ⟨h1.1, K.smul_mem g h1.2⟩) fun h1 ↦ K.smul_mem_base g h1
      have h1 : ((g • h (t, x)).1 : I × X) = (t, g • x) :=
        congrArg (fun p : I × X ↦ (p.1, g • p.2)) (hh (t, x) hp)
      exact Subtype.ext ((hh (t, g • x) hp').trans h1.symm)
  have hid : IsNuEquivalence (ContinuousMap.id Z) (fun (_ : G) _ ↦ rfl) fun _ ↦ ⊤ :=
    fun J _ m _ ↦ isNConnected_of_hasDiskLifting fun q _ a b hab ↦
      ⟨b, hab, b.comp ContinuousMap.snd, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  obtain ⟨F, -, hF, hFG, hFh, -⟩ := K.exists_extend_lift_of_isNuEquivalence
    (ν := fun _ ↦ ⊤) (fun _ _ _ _ ↦ le_top) (ContinuousMap.id Z) (fun _ _ ↦ rfl) hid h
    (by
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
      exact continuousOn_id.congr fun p hp ↦ hh p (hD p hp))
    (fun g t x hp ↦ hg g t x (hD _ hp))
    (fun x ↦ h (1, x)) (by
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
      exact (continuous_const.prodMk continuous_id : Continuous fun x : X ↦ ((1 : I), x)
        ).continuousOn.congr fun x hx ↦ hh _ (.inr hx))
    (fun g x hx ↦ hg g 1 x (.inr hx))
    (fun _ _ ↦ rfl)
  have hFfix : ∀ t, ∀ x ∈ MulAction.fixedPoints H X, x ∈ C → ((F (t, x)).1 : I × X).2 ∈
      MulAction.fixedPoints H X := fun t x hx hxC g ↦ by
    have h1 := hFG (g : G) t x hxC
    rw [show (g : G) • x = x from hx g] at h1
    exact (congrArg (fun p : Z ↦ (p.1 : I × X).2) h1).symm
  have hFC : ∀ p, ((F p).1 : I × X).2 ∈ C := fun p ↦ (F p).2.elim And.right fun h ↦ K.base_subset h
  let W : Set (MulAction.fixedPoints H X) := (↑) ⁻¹' C
  have h1 : Continuous fun p : I × W ↦ ((F (p.1, (p.2 : MulAction.fixedPoints H X))).1 : I × X) :=
    continuous_subtype_val.comp (hF.comp_continuous (by fun_prop) fun p ↦ ⟨mem_univ _, p.2.2⟩)
  let r : C(I × W, I × W) :=
    ⟨fun p ↦ (((F (p.1, (p.2 : MulAction.fixedPoints H X))).1 : I × X).1,
      ⟨⟨((F (p.1, (p.2 : MulAction.fixedPoints H X))).1 : I × X).2, hFfix _ _ p.2.1.2 p.2.2⟩,
        hFC _⟩),
      (continuous_fst.comp h1).prodMk (((continuous_snd.comp h1).subtype_mk _).subtype_mk _)⟩
  refine hasCollarDeformation_of_retraction r (fun p ↦ ?_) fun p hp ↦ ?_
  · exact (F (p.1, (p.2 : MulAction.fixedPoints H X))).2.imp And.left id
  · have hp' : p.1 = 0 ∧ ((p.2 : MulAction.fixedPoints H X) : X) ∈ C ∨
        ((p.2 : MulAction.fixedPoints H X) : X) ∈ D := hp.imp (fun h ↦ ⟨h, p.2.2⟩) id
    have h2 : ((F (p.1, (p.2 : MulAction.fixedPoints H X))).1 : I × X) =
        (p.1, ((p.2 : MulAction.fixedPoints H X) : X)) := by
      rw [hFh _ (hp'.imp id fun h ↦ ⟨mem_univ _, h⟩)]
      exact hh _ hp'
    exact Prod.ext (congrArg (fun q : I × X ↦ q.1) h2)
      (Subtype.ext (Subtype.ext (congrArg (fun q : I × X ↦ q.2) h2)))

end Collar

/-! ### The `G`-space of paths which end at the base point -/

section Paths

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- The `G`-space `P(X, A)` of paths in `X` which begin in the invariant subset `A` and end at the
fixed point `a₀`. -/
def endPathSpace (A : SubMulAction G X) (a₀ : A) (ha₀ : ∀ g : G, g • a₀ = a₀) :
    SubMulAction G C(I, X) where
  carrier := {w | w 0 ∈ A ∧ w 1 = a₀}
  smul_mem' g w hw := ⟨A.smul_mem g hw.1, by
    rw [ContinuousMap.smul_apply, hw.2]
    exact congrArg Subtype.val (ha₀ g)⟩

variable {A : SubMulAction G X} {a₀ : A} {B : SubMulAction G Y} {b₀ : B}

/-- The constant path at the base point. -/
def endPathBase (ha₀ : ∀ g : G, g • a₀ = a₀) : endPathSpace A a₀ ha₀ :=
  ⟨.const I (a₀ : X), a₀.2, rfl⟩

theorem smul_endPathBase (ha₀ : ∀ g : G, g • a₀ = a₀) (g : G) :
    g • endPathBase ha₀ = endPathBase ha₀ :=
  Subtype.ext (ContinuousMap.ext fun _ ↦ congrArg Subtype.val (ha₀ g))

/-- The map `P(X, A) → P(Y, B)` which is induced by a pointed `G`-map of pairs. -/
def endPathMap (ha₀ : ∀ g : G, g • a₀ = a₀) (hb₀ : ∀ g : G, g • b₀ = b₀)
    (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B) :
    PointedEquivariantMap G (endPathSpace A a₀ ha₀) (endPathSpace B b₀ hb₀) (endPathBase ha₀)
      (endPathBase hb₀) :=
  ⟨⟨⟨fun w ↦ ⟨φ.1.toContinuousMap.comp w.1, hφ _ w.2.1, (congrArg φ.1 w.2.2).trans φ.2⟩,
      ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _⟩,
    fun g w ↦ Subtype.ext (ContinuousMap.ext fun t ↦ φ.1.map_smul g (w.1 t))⟩,
    Subtype.ext (ContinuousMap.ext fun _ ↦ φ.2)⟩

variable {S : Type*} [TopologicalSpace S] [MulAction G S] {s₀ : S}

/-- The pointed `G`-map `S → P(X, A)` which is adjoint to a map of pairs
`f : (I ∧ S, ∂I ∧ S) → (X, A)`: it sends `s` to the path `t ↦ f(1 - t, s)`. -/
def coneToPaths (ha₀ : ∀ g : G, g • a₀ = a₀) (f : ConeMap s₀ A a₀) :
    PointedEquivariantMap G S (endPathSpace A a₀ ha₀) s₀ (endPathBase ha₀) :=
  ⟨⟨⟨fun s ↦ ⟨⟨fun t ↦ f.1 (σ t, s), by fun_prop⟩, by
        change f.1 (σ 0, s) ∈ A
        rw [symm_zero]
        exact f.2.2.2.2 s, by
        change f.1 (σ 1, s) = a₀
        rw [symm_one]
        exact f.2.2.1 s⟩,
      (ContinuousMap.curry ⟨fun p : S × I ↦ f.1 (σ p.2, p.1), by fun_prop⟩).continuous.subtype_mk
        _⟩,
    fun g s ↦ Subtype.ext (ContinuousMap.ext fun t ↦ f.2.1 g (σ t) s)⟩,
    Subtype.ext (ContinuousMap.ext fun t ↦ f.2.2.2.1 (σ t))⟩

@[simp]
theorem coneToPaths_apply (ha₀ : ∀ g : G, g • a₀ = a₀) (f : ConeMap s₀ A a₀) (s : S) (t : I) :
    ((coneToPaths ha₀ f).1 s).1 t = f.1 (σ t, s) := rfl

/-- The map `I × S → X` which is adjoint to a family of paths. -/
theorem continuous_pathsToCone {T : Type*} [TopologicalSpace T] {ha₀ : ∀ g : G, g • a₀ = a₀}
    {F : T → endPathSpace A a₀ ha₀} (hF : Continuous F) {r : T → I} (hr : Continuous r) :
    Continuous fun x ↦ (F x).1 (r x) :=
  continuous_eval.comp ((continuous_subtype_val.comp hF).prodMk hr)

/-- **The homotopy classes of maps of pairs `(I ∧ S, ∂I ∧ S) → (X, A)` are the pointed `G`-homotopy
classes of maps `S → P(X, A)`.** -/
def coneClassesEquivPaths (s₀ : S) (ha₀ : ∀ g : G, g • a₀ = a₀) :
    ConeClasses s₀ A a₀ ≃
      PointedEquivariantHomotopyClasses G S (endPathSpace A a₀ ha₀) s₀ (endPathBase ha₀) :=
  Equiv.ofBijective
    (Quotient.map (coneToPaths ha₀) fun f f' ⟨H⟩ ↦ by
      let K : ∀ r, ConeMap s₀ A a₀ := fun r ↦ ⟨⟨fun p ↦ H (r, p), by fun_prop⟩, H.prop' r⟩
      exact ⟨⟨⟨⟨fun p ↦ (coneToPaths ha₀ (K p.1)).1 p.2,
        (ContinuousMap.curry ⟨fun p : (I × S) × I ↦ H (p.1.1, (σ p.2, p.1.2)),
          by fun_prop⟩).continuous.subtype_mk _⟩,
        fun s ↦ Subtype.ext (ContinuousMap.ext fun t ↦ H.apply_zero _),
        fun s ↦ Subtype.ext (ContinuousMap.ext fun t ↦ H.apply_one _)⟩,
        fun r g s ↦ (coneToPaths ha₀ (K r)).1.map_smul g s⟩,
        fun r ↦ (coneToPaths ha₀ (K r)).2⟩) <| by
    constructor
    · rintro ⟨f⟩ ⟨f'⟩ h
      obtain ⟨K, hK⟩ := Quotient.exact h
      refine Quotient.sound ⟨⟨⟨⟨fun p ↦ (K (p.1, p.2.2)).1 (σ p.2.1),
        continuous_pathsToCone (K.continuous.comp (by fun_prop)) (by fun_prop)⟩,
        fun p ↦ ?_, fun p ↦ ?_⟩, fun r ↦ ⟨fun g t s ↦ ?_, fun s ↦ ?_, fun t ↦ ?_, fun s ↦ ?_⟩⟩⟩
      · refine (congrArg (fun w : endPathSpace A a₀ ha₀ ↦ w.1 (σ p.1)) (K.apply_zero p.2)).trans ?_
        exact congrArg (fun t ↦ f.1 (t, p.2)) (symm_symm p.1)
      · refine (congrArg (fun w : endPathSpace A a₀ ha₀ ↦ w.1 (σ p.1)) (K.apply_one p.2)).trans ?_
        exact congrArg (fun t ↦ f'.1 (t, p.2)) (symm_symm p.1)
      · exact congrArg (fun w : endPathSpace A a₀ ha₀ ↦ w.1 (σ t)) (K.map_smul r g s)
      · change (K (r, s)).1 (σ 0) = a₀
        rw [symm_zero]
        exact (K (r, s)).2.2
      · exact congrArg (fun w : endPathSpace A a₀ ha₀ ↦ w.1 (σ t)) (hK r)
      · change (K (r, s)).1 (σ 1) ∈ A
        rw [symm_one]
        exact (K (r, s)).2.1
    · rintro ⟨k⟩
      refine ⟨ConeClasses.mk ⟨⟨fun p ↦ (k.1 p.2).1 (σ p.1),
        continuous_pathsToCone (k.1.continuous.comp continuous_snd) (by fun_prop)⟩,
        fun g t s ↦ ?_, fun s ↦ ?_, fun t ↦ ?_, fun s ↦ ?_⟩, ?_⟩
      · exact congrArg (fun w : endPathSpace A a₀ ha₀ ↦ w.1 (σ t)) (k.1.map_smul g s)
      · change (k.1 s).1 (σ 0) = a₀
        rw [symm_zero]
        exact (k.1 s).2.2
      · exact congrArg (fun w : endPathSpace A a₀ ha₀ ↦ w.1 (σ t)) k.2
      · change (k.1 s).1 (σ 1) ∈ A
        rw [symm_one]
        exact (k.1 s).2.1
      · refine congrArg (Quotient.mk _) (Subtype.ext (EquivariantMap.ext fun s ↦
          Subtype.ext (ContinuousMap.ext fun t ↦ ?_)))
        exact congrArg (k.1 s).1 (symm_symm t)

/-- The bijection of the relative classes with the classes of maps to the path space is natural. -/
theorem coneClassesEquivPaths_map (ha₀ : ∀ g : G, g • a₀ = a₀) (hb₀ : ∀ g : G, g • b₀ = b₀)
    (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B) (c : ConeClasses s₀ A a₀) :
    coneClassesEquivPaths s₀ hb₀ (ConeClasses.map s₀ φ hφ c) =
      pointedPostcomp (endPathMap ha₀ hb₀ φ hφ) (coneClassesEquivPaths s₀ ha₀ c) := by
  induction c using Quotient.inductionOn with | h f => rfl

end Paths

/-! ### Excision -/

section Excision

variable {G : Type v} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The part `C^H` of the fixed point set `X^H` in the subset `C` of `X`. -/
abbrev fixedSlice (H : Subgroup G) (C : Set X) : Set (MulAction.fixedPoints H X) :=
  Subtype.val ⁻¹' C

/-- The relative homotopy groups `π_i(C^H, C^H ∩ D^H, b)` are trivial for `0 < i < p` and all base
points `b`. -/
def FixedPairVanishes (C D : Set X) (H : Subgroup G) (p : ℕ) : Prop :=
  ∀ k, k + 1 < p → ∀ b : (Subtype.val ⁻¹' fixedSlice H D : Set (fixedSlice H C)),
    Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset (X := TopCat.of (fixedSlice H C))
      (Subtype.val ⁻¹' fixedSlice H D : Set (fixedSlice H C)), b⟩)

theorem FixedPairVanishes.hasDiskLifting {C D : Set X} {H : Subgroup G} {p : ℕ}
    (h : FixedPairVanishes C D H p) {k : ℕ} (hk : 1 ≤ k) (hkp : k < p) :
    HasDiskLifting (ContinuousMap.subtypeVal
      (Subtype.val ⁻¹' fixedSlice H D : Set (fixedSlice H C))) k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hasDiskLifting_subtypeVal_of_subsingleton (h k hkp)

/-- The intersection with `X₁` as an invariant subset of the `G`-space `X₂`. -/
def interIn (X₁ X₂ : SubMulAction G X) : SubMulAction G X₂ where
  carrier := (↑) ⁻¹' (X₁ : Set X)
  smul_mem' g _ h := X₁.smul_mem g h

variable {X₁ X₂ : SubMulAction G X} {a₀ : X}

/-- The inclusion `(X₂, X₁ ∩ X₂) → (X, X₁)` as a pointed `G`-map. -/
def excisionInclusion (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂) :
    PointedEquivariantMap G X₂ X ((⟨⟨a₀, h₂⟩, h₁⟩ : interIn X₁ X₂) : X₂) ((⟨a₀, h₁⟩ : X₁) : X) :=
  ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The map `[I ∧ S, ∂I ∧ S; X₂, X₁ ∩ X₂]⁰_G → [I ∧ S, ∂I ∧ S; X, X₁]⁰_G` which is induced by the
inclusion. -/
def coneExcision {S : Type*} [TopologicalSpace S] [MulAction G S] (s₀ : S) (h₁ : a₀ ∈ X₁)
    (h₂ : a₀ ∈ X₂) : ConeClasses s₀ (interIn X₁ X₂) ⟨⟨a₀, h₂⟩, h₁⟩ →
      ConeClasses s₀ X₁ ⟨a₀, h₁⟩ :=
  ConeClasses.map s₀ (excisionInclusion h₁ h₂) fun _ h ↦ h

/-- The map `P(X₂, X₁ ∩ X₂) → P(X, X₁)` of path spaces. -/
def pathExcision [ContinuousConstSMul G X] (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁)
    (h₂ : a₀ ∈ X₂) :
    PointedEquivariantMap G
      (endPathSpace (interIn X₁ X₂) ⟨⟨a₀, h₂⟩, h₁⟩ fun g ↦ Subtype.ext (Subtype.ext (ha₀ g)))
      (endPathSpace X₁ ⟨a₀, h₁⟩ fun g ↦ Subtype.ext (ha₀ g)) (endPathBase _) (endPathBase _) :=
  endPathMap _ _ (excisionInclusion h₁ h₂) fun _ h ↦ h

/-- On the fixed point sets of `H` the map `P(X₂, X₁ ∩ X₂) → P(X, X₁)` is the inclusion of the
corresponding spaces of paths in `X^H`. -/
theorem hasDiskLifting_fixedSetMap_pathExcision [ContinuousConstSMul G X]
    (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂) (H : Subgroup G) {n : ℕ}
    (h : HasDiskLifting (pathInclusion (fixedSlice H (X₁ : Set X)) (fixedSlice H (X₂ : Set X))
      (y₀ := ⟨a₀, fun g ↦ ha₀ g⟩) h₂) n) :
    HasDiskLifting (fixedSetMap (pathExcision ha₀ h₁ h₂).1.toContinuousMap
      (pathExcision ha₀ h₁ h₂).1.map_smul H) n := by
  set F := MulAction.fixedPoints H X with hF
  let P₂ := endPathSpace (interIn X₁ X₂) ⟨⟨a₀, h₂⟩, h₁⟩ fun g ↦ Subtype.ext (Subtype.ext (ha₀ g))
  let P₁ := endPathSpace X₁ ⟨a₀, h₁⟩ fun g ↦ Subtype.ext (ha₀ g)
  let Z₁ : Set F := fixedSlice H (X₁ : Set X)
  let Z₂ : Set F := fixedSlice H (X₂ : Set X)
  let z₀ : F := ⟨a₀, fun g ↦ ha₀ g⟩
  have hfix₂ : ∀ (w : MulAction.fixedPoints H P₂) t, ((w.1.1 t : X₂) : X) ∈ F := fun w t g ↦
    congrArg (fun w : P₂ ↦ ((w.1 t : X₂) : X)) (w.2 g)
  have hfix₁ : ∀ (w : MulAction.fixedPoints H P₁) t, w.1.1 t ∈ F := fun w t g ↦
    congrArg (fun w : P₁ ↦ w.1 t) (w.2 g)
  let i : C(MulAction.fixedPoints H P₂, PathsFromTo ((↑) ⁻¹' Z₁ : Set Z₂) {(⟨z₀, h₂⟩ : Z₂)}) :=
    pathsCurry ⟨fun p ↦ ⟨⟨((p.2.1.1 p.1 : X₂) : X), hfix₂ p.2 p.1⟩, (p.2.1.1 p.1).2⟩, by
      have : Continuous fun p : I × MulAction.fixedPoints H P₂ ↦ p.2.1.1 p.1 :=
        continuous_pathsToCone (continuous_subtype_val.comp continuous_snd) continuous_fst
      exact ((continuous_subtype_val.comp this).subtype_mk _).subtype_mk _⟩
      (fun w ↦ w.1.2.1) fun w ↦ Subtype.ext (Subtype.ext (congrArg (fun x : X₂ ↦ (x : X)) w.1.2.2))
  let j : C(MulAction.fixedPoints H P₁, PathsFromTo Z₁ {z₀}) :=
    pathsCurry ⟨fun p ↦ ⟨p.2.1.1 p.1, hfix₁ p.2 p.1⟩,
      (continuous_pathsToCone (continuous_subtype_val.comp continuous_snd)
        continuous_fst).subtype_mk _⟩ (fun w ↦ w.1.2.1) fun w ↦ Subtype.ext w.1.2.2
  have hc₂ : Continuous fun p : PathsFromTo ((↑) ⁻¹' Z₁ : Set Z₂) {(⟨z₀, h₂⟩ : Z₂)} × I ↦
      p.1.1 p.2 := continuous_pathsFromTo_eval continuous_fst continuous_snd
  have hc₁ : Continuous fun p : PathsFromTo Z₁ {z₀} × I ↦ p.1.1 p.2 :=
    continuous_pathsFromTo_eval continuous_fst continuous_snd
  let r₀ : C(PathsFromTo ((↑) ⁻¹' Z₁ : Set Z₂) {(⟨z₀, h₂⟩ : Z₂)} × I, X₂) :=
    ⟨fun p ↦ ⟨((p.1.1 p.2 : Z₂) : F), (p.1.1 p.2).2⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp hc₂)).subtype_mk _⟩
  let r : C(PathsFromTo ((↑) ⁻¹' Z₁ : Set Z₂) {(⟨z₀, h₂⟩ : Z₂)}, MulAction.fixedPoints H P₂) :=
    ⟨fun w ↦ ⟨⟨r₀.curry w, w.2.1,
        Subtype.ext (congrArg (fun z : Z₂ ↦ ((z : F) : X)) (pathsFromTo_end w))⟩,
        fun g ↦ Subtype.ext (ContinuousMap.ext fun t ↦ Subtype.ext ((w.1 t).1.2 g))⟩,
      (r₀.curry.continuous.subtype_mk _).subtype_mk _⟩
  let s₀ : C(PathsFromTo Z₁ {z₀} × I, X) := ⟨fun p ↦ (p.1.1 p.2 : F),
    continuous_subtype_val.comp hc₁⟩
  let s : C(PathsFromTo Z₁ {z₀}, MulAction.fixedPoints H P₁) :=
    ⟨fun w ↦ ⟨⟨s₀.curry w, w.2.1, congrArg (fun z : F ↦ (z : X)) (pathsFromTo_end w)⟩,
        fun g ↦ Subtype.ext (ContinuousMap.ext fun t ↦ (w.1 t).2 g)⟩,
      (s₀.curry.continuous.subtype_mk _).subtype_mk _⟩
  exact h.of_homotopyRetract i j r s (fun _ ↦ rfl) (fun _ ↦ rfl)
    (ContinuousMap.Homotopy.refl (ContinuousMap.id _))
    (ContinuousMap.Homotopy.refl (ContinuousMap.id _)) fun _ _ ↦ rfl

variable [TopologicalSpace G] [ContinuousSMul G X] {p q : Subgroup G → ℕ}

/-- **The map `P(X₂, X₁ ∩ X₂) → P(X, X₁)` is highly connected on all fixed point sets.** Here
`X = X₁ ∪ X₂`, the pairs `(X₁, X₁ ∩ X₂)` and `(X₂, X₁ ∩ X₂)` are relative `G`-complexes, and
`π_i(X₁^H, X₁^H ∩ X₂^H) = 0` for `0 < i < p_H`, `π_i(X₂^H, X₁^H ∩ X₂^H) = 0` for `0 < i < q_H`. -/
theorem isNuEquivalence_pathExcision (hcov : (X₁ : Set X) ∪ X₂ = univ)
    (K₁ : RelGCWComplex G (X₁ : Set X) (X₁ ∩ X₂)) (K₂ : RelGCWComplex G (X₂ : Set X) (X₁ ∩ X₂))
    (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂)
    (hp : ∀ H, FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
    (hq : ∀ H, FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
    {ν : Subgroup G → ℕ} (hν : ∀ H, ν H + 2 < p H + q H) :
    IsNuEquivalence (pathExcision ha₀ h₁ h₂).1.toContinuousMap
      (pathExcision ha₀ h₁ h₂).1.map_smul fun H ↦ (ν H : ℕ∞) := by
  intro H _ m hm
  have hm' : m ≤ ν H := Nat.cast_le.1 hm
  refine isNConnected_of_hasDiskLifting fun n hn ↦ ?_
  refine hasDiskLifting_fixedSetMap_pathExcision ha₀ h₁ h₂ H ?_
  have e₁ : (Subtype.val ⁻¹' fixedSlice H (X₁ ∩ X₂ : Set X) : Set (fixedSlice H (X₁ : Set X))) =
      Subtype.val ⁻¹' fixedSlice H (X₂ : Set X) := ext fun x ↦ ⟨And.right, fun h ↦ ⟨x.2, h⟩⟩
  have e₂ : (Subtype.val ⁻¹' fixedSlice H (X₁ ∩ X₂ : Set X) : Set (fixedSlice H (X₂ : Set X))) =
      Subtype.val ⁻¹' fixedSlice H (X₁ : Set X) := ext fun x ↦ ⟨And.left, fun h ↦ ⟨h, x.2⟩⟩
  have hνH := hν H
  refine hasDiskLifting_pathInclusion_of_isClosed (p := p H - 1) (q := q H - 1)
    (K₁.isClosed.preimage continuous_subtype_val) (K₂.isClosed.preimage continuous_subtype_val)
    (by rw [← preimage_union, hcov, preimage_univ])
    (e₁ ▸ K₁.hasCollarDeformation_fixedPoints H) (e₂ ▸ K₂.hasCollarDeformation_fixedPoints H)
    h₁ h₂ (fun k hk hk' ↦ e₁ ▸ (hp H).hasDiskLifting hk (by omega))
    (fun k hk hk' ↦ e₂ ▸ (hq H).hasDiskLifting hk (by omega)) (by omega)

variable (K₁ : RelGCWComplex G (X₁ : Set X) (X₁ ∩ X₂))
  (K₂ : RelGCWComplex G (X₂ : Set X) (X₁ ∩ X₂))
include K₁ K₂

/-- **Excision for relative equivariant homotopy sets, surjectivity.** Let `X = X₁ ∪ X₂` and let
`(X₁, X₁ ∩ X₂)`, `(X₂, X₁ ∩ X₂)` be relative `G`-complexes with `π_i(X₁^H, X₁^H ∩ X₂^H) = 0` for
`0 < i < p_H` and `π_i(X₂^H, X₁^H ∩ X₂^H) = 0` for `0 < i < q_H`. Let `S` be a pointed `G`-complex
with `Dim S ≤ ν`, where `ν(H) + 2 < p_H + q_H`. Then
`[I ∧ S, ∂I ∧ S; X₂, X₁ ∩ X₂]⁰_G → [I ∧ S, ∂I ∧ S; X, X₁]⁰_G` is surjective. -/
theorem surjective_coneExcision {S : Type w} [TopologicalSpace S] [MulAction G S]
    [ContinuousSMul G S] {s₀ : S} (K : RelGCWComplex G (univ : Set S) {s₀})
    (hcov : (X₁ : Set X) ∪ X₂ = univ) (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂)
    (hp : ∀ H, FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
    (hq : ∀ H, FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
    {ν : Subgroup G → ℕ} (hν : ∀ H, ν H + 2 < p H + q H) (hK : K.DimLE fun H ↦ (ν H : ℕ∞)) :
    Function.Surjective (coneExcision (X₁ := X₁) (X₂ := X₂) s₀ h₁ h₂) := by
  have ha₂ : ∀ g : G, g • (⟨⟨a₀, h₂⟩, h₁⟩ : interIn X₁ X₂) = ⟨⟨a₀, h₂⟩, h₁⟩ := fun g ↦
    Subtype.ext (Subtype.ext (ha₀ g))
  have ha₁ : ∀ g : G, g • (⟨a₀, h₁⟩ : X₁) = ⟨a₀, h₁⟩ := fun g ↦ Subtype.ext (ha₀ g)
  have h := K.surjective_pointedPostcomp hK (pathExcision ha₀ h₁ h₂) (smul_endPathBase _)
    (isNuEquivalence_pathExcision hcov K₁ K₂ ha₀ h₁ h₂ hp hq hν)
  intro c
  obtain ⟨d, hd⟩ := h (coneClassesEquivPaths s₀ ha₁ c)
  refine ⟨(coneClassesEquivPaths s₀ ha₂).symm d, (coneClassesEquivPaths s₀ ha₁).injective ?_⟩
  refine (coneClassesEquivPaths_map ha₂ ha₁ (excisionInclusion h₁ h₂) (fun _ h ↦ h) _).trans ?_
  rw [Equiv.apply_symm_apply]
  exact hd

/-- **Excision for relative equivariant homotopy sets, bijectivity.** In the situation of
`TopComb.surjective_coneExcision` the map
`[I ∧ S, ∂I ∧ S; X₂, X₁ ∩ X₂]⁰_G → [I ∧ S, ∂I ∧ S; X, X₁]⁰_G` is bijective if `Dim S < ν`. -/
theorem bijective_coneExcision {S : Type w} [TopologicalSpace S] [MulAction G S]
    [ContinuousSMul G S] {s₀ : S} (K : RelGCWComplex G (univ : Set S) {s₀})
    (hcov : (X₁ : Set X) ∪ X₂ = univ) (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂)
    (hp : ∀ H, FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
    (hq : ∀ H, FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
    {ν : Subgroup G → ℕ} (hν : ∀ H, ν H + 2 < p H + q H) (hK : K.DimLT fun H ↦ (ν H : ℕ∞)) :
    Function.Bijective (coneExcision (X₁ := X₁) (X₂ := X₂) s₀ h₁ h₂) := by
  have ha₂ : ∀ g : G, g • (⟨⟨a₀, h₂⟩, h₁⟩ : interIn X₁ X₂) = ⟨⟨a₀, h₂⟩, h₁⟩ := fun g ↦
    Subtype.ext (Subtype.ext (ha₀ g))
  have ha₁ : ∀ g : G, g • (⟨a₀, h₁⟩ : X₁) = ⟨a₀, h₁⟩ := fun g ↦ Subtype.ext (ha₀ g)
  refine ⟨fun c d hcd ↦ ?_, surjective_coneExcision K₁ K₂ K hcov ha₀ h₁ h₂ hp hq hν hK.dimLE⟩
  have h := K.bijective_pointedPostcomp hK (pathExcision ha₀ h₁ h₂) (smul_endPathBase _)
    (isNuEquivalence_pathExcision hcov K₁ K₂ ha₀ h₁ h₂ hp hq hν)
  refine (coneClassesEquivPaths s₀ ha₂).injective (h.1 ?_)
  have h3 := fun c ↦ coneClassesEquivPaths_map (s₀ := s₀) ha₂ ha₁ (excisionInclusion h₁ h₂)
    (fun _ h ↦ h) c
  exact (h3 c).symm.trans ((congrArg _ hcd).trans (h3 d))

end Excision

/-! ### Spheres of representations -/

section Sphere

variable {G : Type v} [Group G] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

/-- Conjugate subgroups have fixed spaces of the same dimension. -/
theorem finrank_repFixed_conj (H : Subgroup G) (g : G) :
    finrank ℝ (repFixed V (H.map (MulAut.conj g).toMonoidHom)) = finrank ℝ (repFixed V H) := by
  let e : V ≃ₗ[ℝ] V := DistribMulAction.toLinearEquiv ℝ V g
  have h : repFixed V (H.map (MulAut.conj g).toMonoidHom) =
      (repFixed V H).map (e : V →ₗ[ℝ] V) := by
    ext v
    rw [Submodule.mem_map]
    constructor
    · intro hv
      refine ⟨g⁻¹ • v, fun k hk ↦ ?_, smul_inv_smul g v⟩
      have := hv (g * k * g⁻¹) ⟨k, hk, rfl⟩
      rw [mul_smul, mul_smul] at this
      exact eq_inv_smul_iff.2 this
    · rintro ⟨w, hw, rfl⟩ _ ⟨k, hk, rfl⟩
      change (g * k * g⁻¹) • g • w = g • w
      rw [smul_smul, inv_mul_cancel_right, mul_smul, hw k hk]
  rw [h]
  exact LinearEquiv.finrank_map_eq e _

/-- The dimensions of the cells of a relative `G`-complex are bounded by a representation if this
holds for the isotropy groups of the cells. -/
theorem RelGCWComplex.dimLE_finrank_repFixed [TopologicalSpace G] {X : Type u}
    [TopologicalSpace X] [MulAction G X] {C D : Set X} (K : RelGCWComplex G C D)
    (h : ∀ n (j : K.cell n), n ≤ finrank ℝ (repFixed V (K.isotropy n j))) :
    K.DimLE fun H ↦ (finrank ℝ (repFixed V H) : ℕ∞) := by
  intro n x hx hx'
  obtain ⟨j, g, y, hy, rfl⟩ := (K.cells n).exists_eq x hx hx'
  have h1 : MulAction.stabilizer G ((K.cells n).charMap j y) = K.isotropy n j := by
    ext k
    rw [MulAction.mem_stabilizer_iff]
    constructor
    · intro hk
      have h := (K.cells n).injective (g := k) (g' := 1) hy hy (by rwa [one_smul])
      simpa using (K.isotropy n j).inv_mem h.2.2
    · exact fun hk ↦ (K.cells n).smul_charMap j k hk y
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, h1]
  exact Nat.cast_le.2 ((h n j).trans (finrank_repFixed_conj _ g).ge)

variable [FiniteDimensional ℝ V] [Finite G] [ContinuousConstSMul G V] [TopologicalSpace G]
  [DiscreteTopology G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {X₁ X₂ : SubMulAction G X} {a₀ : X} {p q : Subgroup G → ℕ}
  (K₁ : RelGCWComplex G (X₁ : Set X) (X₁ ∩ X₂)) (K₂ : RelGCWComplex G (X₂ : Set X) (X₁ ∩ X₂))
include K₁ K₂

variable (V) in
/-- **Excision for the relative homotopy sets of a representation, surjectivity.** In the situation
of `TopComb.surjective_coneExcision` for a finite group `G`, the map
`[I ∧ S^V, ∂I ∧ S^V; X₂, X₁ ∩ X₂]⁰_G → [I ∧ S^V, ∂I ∧ S^V; X, X₁]⁰_G` is surjective if
`dim V^H + 2 < p_H + q_H` for all subgroups `H`. -/
theorem surjective_coneClasses_excision (hcov : (X₁ : Set X) ∪ X₂ = univ)
    (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂)
    (hp : ∀ H, FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
    (hq : ∀ H, FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
    (hV : ∀ H : Subgroup G, finrank ℝ (repFixed V H) + 2 < p H + q H) :
    Function.Surjective (coneExcision (X₁ := X₁) (X₂ := X₂) (∞ : OnePoint V) h₁ h₂) := by
  have : ContinuousSMul G V := continuousSMul_of_discreteTopology G V
  have : ContinuousSMul G (OnePoint V) := inferInstance
  obtain ⟨K, hK⟩ := RepSphere.exists_pointedGCWComplex_onePoint G V
  exact surjective_coneExcision K₁ K₂ K hcov ha₀ h₁ h₂ hp hq hV (K.dimLE_finrank_repFixed hK)

variable (V) in
/-- **Excision for the relative homotopy sets of a representation, bijectivity.** In the situation
of `TopComb.surjective_coneExcision` for a finite group `G`, the map
`[I ∧ S^V, ∂I ∧ S^V; X₂, X₁ ∩ X₂]⁰_G → [I ∧ S^V, ∂I ∧ S^V; X, X₁]⁰_G` is bijective if
`dim V^H + 3 < p_H + q_H` for all subgroups `H`. -/
theorem bijective_coneClasses_excision (hcov : (X₁ : Set X) ∪ X₂ = univ)
    (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂)
    (hp : ∀ H, FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
    (hq : ∀ H, FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
    (hV : ∀ H : Subgroup G, finrank ℝ (repFixed V H) + 3 < p H + q H) :
    Function.Bijective (coneExcision (X₁ := X₁) (X₂ := X₂) (∞ : OnePoint V) h₁ h₂) := by
  have : ContinuousSMul G V := continuousSMul_of_discreteTopology G V
  have : ContinuousSMul G (OnePoint V) := inferInstance
  obtain ⟨K, hK⟩ := RepSphere.exists_pointedGCWComplex_onePoint G V
  refine bijective_coneExcision K₁ K₂ K hcov ha₀ h₁ h₂ hp hq
    (ν := fun H ↦ finrank ℝ (repFixed V H) + 1) hV fun n x hx hx' ↦ ?_
  exact Nat.cast_lt.2 (Nat.lt_succ_of_le (Nat.cast_le.1 (K.dimLE_finrank_repFixed hK n x hx hx')))

end Sphere

end TopComb
