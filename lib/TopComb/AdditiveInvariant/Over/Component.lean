module

public import TopComb.TransformationGroups.OrbitCategories
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Objects of the component category by points

Let `X` be a `G`-space. An object `α` of the component category `π₀(G, X)` of T. tom Dieck,
*Transformation Groups*, I(10.3), is a `G`-homotopy class of `G`-maps `G/H → X`. It is identified
with a path component `X^H_α` of `X^H` (p. 232).

* `TopComb.fixedSet H X`: the fixed point set `X^H`, as a set.
* `TopComb.OrbitComponent.component α = X^H_α`; `OrbitComponent.ofPoint H hH hx`: the object with
  `X^H_α` the path component of `x ∈ X^H`; every object has this form (`exists_eq_ofPoint`).
* `OrbitComponent.nonempty_hom_iff`, `OrbitComponent.nonempty_iso_iff`: there is a morphism (an
  isomorphism) from `α` to `β` when some `g` maps a point of `β` to a point of `α` and
  `H_α ⊆ g H_β g⁻¹` (`H_α = g H_β g⁻¹`).
* `TopComb.ComponentClass G X`: the set `Is π₀(G, X)` of isomorphism classes of objects.
* `OrbitComponent.stabilizer α`: the group `N_α H` of the elements of `NH` which map `X^H_α` to
  itself. The automorphism group of `α` is `N_α H / H` (`exists_iso_homogeneousMap`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

namespace TopComb

universe u v

/-! ### Fixed point sets -/

section FixedSet

variable {G : Type u} [Group G] (H : Subgroup G) (X : Type v) [MulAction G X]

/-- The fixed point set `X^H`. -/
def fixedSet : Set X := {x | ∀ h ∈ H, h • x = x}

variable {H X}

theorem mem_fixedSet {x : X} : x ∈ fixedSet H X ↔ ∀ h ∈ H, h • x = x := Iff.rfl

/-- `g X^H = X^K` for `K = g H g⁻¹`; here only the inclusion needed for `K ⊆ g H g⁻¹`. -/
theorem smul_mem_fixedSet {K : Subgroup G} {g : G} (h : ∀ k ∈ K, g⁻¹ * k * g ∈ H) {x : X}
    (hx : x ∈ fixedSet H X) : g • x ∈ fixedSet K X := by
  intro k hk
  have h1 := hx _ (h k hk)
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at h1
  exact h1

theorem smul_mem_fixedSet_of_mem_normalizer {g : G} (hg : g ∈ Subgroup.normalizer (H : Set G))
    {x : X} (hx : x ∈ fixedSet H X) : g • x ∈ fixedSet H X :=
  smul_mem_fixedSet (fun k hk ↦ (Subgroup.mem_normalizer_iff''.1 hg k).1 hk) hx

variable [TopologicalSpace X] [TopologicalSpace G] [ContinuousSMul G X]

/-- Translation of paths in fixed point sets. -/
theorem _root_.JoinedIn.smul_fixedSet {K : Subgroup G} {g : G} (h : ∀ k ∈ K, g⁻¹ * k * g ∈ H)
    {x y : X} (hxy : JoinedIn (fixedSet H X) x y) :
    JoinedIn (fixedSet K X) (g • x) (g • y) := by
  obtain ⟨γ, hγ⟩ := hxy
  exact ⟨γ.map (continuous_const_smul g), fun t ↦ smul_mem_fixedSet h (hγ t)⟩

end FixedSet

namespace OrbitComponent

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
  [MulAction G X]

/-- The path component `X^H_α` of `X^H` of an object `α : G/H → X` of `π₀(G, X)`: the points
`x(eH)` for the `G`-maps `x : G/H → X` in the class `α`. -/
def component (α : OrbitComponent G X) : Set X :=
  {a | ∃ x : EquivariantMap G (G ⧸ α.sub) X, x ((1 : G) : G ⧸ α.sub) = a ∧
    α.cls = EquivariantHomotopyClasses.mk x}

theorem component_nonempty (α : OrbitComponent G X) : α.component.Nonempty := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep α.cls
  exact ⟨_, x, rfl, hx.symm⟩

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- The `G`-map `G/H → X`, `gH ↦ g x`, for `x ∈ X^H`. -/
def pointMap (H : Subgroup G) {x : X} (hx : x ∈ fixedSet H X) : EquivariantMap G (G ⧸ H) X :=
  (fixedPointEquiv H).symm ⟨x, hx⟩

omit [IsTopologicalGroup G] in
theorem pointMap_mk (H : Subgroup G) {x : X} (hx : x ∈ fixedSet H X) (g : G) :
    pointMap H hx (g : G ⧸ H) = g • x := rfl

omit [IsTopologicalGroup G] in
theorem pointMap_one (H : Subgroup G) {x : X} (hx : x ∈ fixedSet H X) :
    pointMap H hx ((1 : G) : G ⧸ H) = x := one_smul G x

/-- The object of `π₀(G, X)` defined by a point `x` of `X^H`. -/
def ofPoint (H : Subgroup G) (hH : IsClosed (H : Set G)) {x : X} (hx : x ∈ fixedSet H X) :
    OrbitComponent G X :=
  ⟨H, hH, .mk (pointMap H hx)⟩

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem map_one_mem_fixedSet {H : Subgroup G} (x : EquivariantMap G (G ⧸ H) X) :
    x ((1 : G) : G ⧸ H) ∈ fixedSet H X := fun h hh ↦ by
  rw [← x.map_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  congr 1
  exact QuotientGroup.eq.2 (by simpa using hh)

/-- `G`-maps `G/H → X` are `G`-homotopic when their values at `eH` are joined in `X^H`. -/
theorem mk_eq_mk_iff_joinedIn {H : Subgroup G} (x y : EquivariantMap G (G ⧸ H) X) :
    EquivariantHomotopyClasses.mk x = EquivariantHomotopyClasses.mk y ↔
      JoinedIn (fixedSet H X) (x ((1 : G) : G ⧸ H)) (y ((1 : G) : G ⧸ H)) := by
  rw [EquivariantHomotopyClasses.mk_eq_mk_iff, equivariantHomotopic_iff_joined,
    joinedIn_iff_joined (map_one_mem_fixedSet x) (map_one_mem_fixedSet y)]
  rfl

theorem mem_component_iff {α : OrbitComponent G X} (x : EquivariantMap G (G ⧸ α.sub) X) :
    x ((1 : G) : G ⧸ α.sub) ∈ α.component ↔ α.cls = EquivariantHomotopyClasses.mk x := by
  refine ⟨?_, fun h ↦ ⟨x, rfl, h⟩⟩
  rintro ⟨y, hyx, hy⟩
  rw [hy, mk_eq_mk_iff_joinedIn, hyx]
  exact JoinedIn.refl (map_one_mem_fixedSet x)

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem component_subset (α : OrbitComponent G X) : α.component ⊆ fixedSet α.sub X := by
  rintro _ ⟨x, rfl, -⟩
  exact map_one_mem_fixedSet x

/-- `X^H_α` is a path component of `X^H`. -/
theorem mem_component_iff_joinedIn {α : OrbitComponent G X} {a b : X} (ha : a ∈ α.component) :
    b ∈ α.component ↔ JoinedIn (fixedSet α.sub X) a b := by
  obtain ⟨x, rfl, hx⟩ := ha
  constructor
  · rintro ⟨y, rfl, hy⟩
    exact (mk_eq_mk_iff_joinedIn x y).1 (hx.symm.trans hy)
  · intro h
    refine ⟨pointMap α.sub h.target_mem, pointMap_one _ _, ?_⟩
    rw [hx, mk_eq_mk_iff_joinedIn, pointMap_one]
    exact h

theorem component_ofPoint {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) :
    (ofPoint H hH hx).component = {y | JoinedIn (fixedSet H X) x y} := by
  ext y
  exact mem_component_iff_joinedIn (α := ofPoint H hH hx) ⟨pointMap H hx, pointMap_one H hx, rfl⟩

theorem mem_component_ofPoint {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) : x ∈ (ofPoint H hH hx).component := by
  rw [component_ofPoint]
  exact JoinedIn.refl hx

/-- An object is determined by its subgroup and a point of its component. -/
theorem eq_ofPoint {α : OrbitComponent G X} {x : X} (hx : x ∈ α.component) :
    α = ofPoint α.sub α.isClosed_sub (α.component_subset hx) := by
  obtain ⟨H, hH, c⟩ := α
  have : c = .mk (pointMap H (component_subset _ hx)) := by
    refine (mem_component_iff (α := ⟨H, hH, c⟩) _).1 ?_
    rw [pointMap_one]
    exact hx
  exact OrbitComponent.ext rfl (heq_of_eq this)

theorem exists_eq_ofPoint (α : OrbitComponent G X) :
    ∃ (x : X) (hx : x ∈ fixedSet α.sub X), α = ofPoint α.sub α.isClosed_sub hx := by
  obtain ⟨x, hx⟩ := α.component_nonempty
  exact ⟨x, _, eq_ofPoint hx⟩

/-! ### Morphisms -/

omit [ContinuousSMul G X] [TopologicalSpace X] [MulAction G X] in
theorem homogeneousMap_comp_eq_id {H K : Subgroup G} {a b : G}
    (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K) (hb : ∀ h ∈ K, b * h * b⁻¹ ∈ H) (hab : b * a = 1)
    (q : G ⧸ H) : homogeneousMap K H b hb (homogeneousMap H K a ha q) = q := by
  induction q using QuotientGroup.induction_on with
  | H c =>
    rw [homogeneousMap_mk, homogeneousMap_mk, mul_assoc, ← mul_inv_rev, hab, inv_one, mul_one]

/-- A morphism `α ⟶ β` from `g` with `H_α ⊆ g H_β g⁻¹` and `g X_β ∩ X_α ≠ ∅`, given by
`uH_α ↦ u g H_β`. -/
theorem precomp_eq_of_mem {α β : OrbitComponent G X} {g : G}
    (hg : ∀ h ∈ α.sub, g⁻¹ * h * g ∈ β.sub) {y : X} (hy : y ∈ β.component)
    (hgy : g • y ∈ α.component) :
    EquivariantHomotopyClasses.precomp
      (homogeneousMap α.sub β.sub g⁻¹ (by simpa using hg)) β.cls = α.cls := by
  obtain ⟨x, rfl, hx⟩ := hy
  rw [hx, EquivariantHomotopyClasses.precomp_mk]
  refine ((mem_component_iff _).1 ?_).symm
  rw [EquivariantMap.comp_apply, homogeneousMap_mk, one_mul, inv_inv, apply_mk_eq_smul]
  exact hgy

/-- **Morphisms of `π₀(G, X)`**: there is a morphism `α → β` exactly when some `g` with
`H_α ⊆ g H_β g⁻¹` maps a point of `X^{H_β}_β` into `X^{H_α}_α`. -/
theorem nonempty_hom_iff {α β : OrbitComponent G X} :
    Nonempty (α ⟶ β) ↔ ∃ g : G, (∀ h ∈ α.sub, g⁻¹ * h * g ∈ β.sub) ∧
      ∃ y ∈ β.component, g • y ∈ α.component := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨a, ha, rfl⟩ := exists_eq_homogeneousMap σ
    refine ⟨a⁻¹, by simpa using ha, ?_⟩
    obtain ⟨y, hy⟩ := Quotient.exists_rep β.cls
    refine ⟨_, ⟨y, rfl, hy.symm⟩, y.comp (homogeneousMap _ _ a ha), ?_, ?_⟩
    · rw [EquivariantMap.comp_apply, homogeneousMap_mk, one_mul, apply_mk_eq_smul]
    · rw [← hσ, ← hy]
      rfl
  · rintro ⟨g, hg, y, hy, hgy⟩
    exact ⟨⟨_, precomp_eq_of_mem hg hy hgy⟩⟩

/-- **Isomorphic objects of `π₀(G, X)`**: `α` and `β` are isomorphic exactly when some `g` with
`H_α = g H_β g⁻¹` maps a point of `X^{H_β}_β` into `X^{H_α}_α`. -/
theorem nonempty_iso_iff {α β : OrbitComponent G X} :
    Nonempty (α ≅ β) ↔ ∃ g : G, (∀ h, h ∈ α.sub ↔ g⁻¹ * h * g ∈ β.sub) ∧
      ∃ y ∈ β.component, g • y ∈ α.component := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨g, hg, y, hy, hgy⟩ := nonempty_hom_iff.1 ⟨e.hom⟩
    obtain ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩, h1, h2⟩ := e
    obtain ⟨a, ha, rfl⟩ := exists_eq_homogeneousMap σ
    obtain ⟨b, hb, rfl⟩ := exists_eq_homogeneousMap τ
    have h3 := DFunLike.congr_fun (congrArg Subtype.val h1) ((1 : G) : G ⧸ α.sub)
    change homogeneousMap _ _ b hb (homogeneousMap _ _ a ha ((1 : G) : G ⧸ α.sub)) = _ at h3
    rw [homogeneousMap_mk, homogeneousMap_mk] at h3
    have hba : b * a ∈ α.sub := by
      have := QuotientGroup.eq.1 h3
      simpa [mul_assoc] using this
    refine ⟨a⁻¹, fun h ↦ ⟨fun hh ↦ by simpa using ha h hh, fun hh ↦ ?_⟩, ?_⟩
    · have h4 := α.sub.mul_mem (α.sub.mul_mem (α.sub.inv_mem hba) (hb _ hh)) hba
      simpa [mul_assoc] using h4
    · obtain ⟨y, hy⟩ := Quotient.exists_rep β.cls
      refine ⟨_, ⟨y, rfl, hy.symm⟩, y.comp (homogeneousMap _ _ a ha), ?_, ?_⟩
      · rw [EquivariantMap.comp_apply, homogeneousMap_mk, one_mul, apply_mk_eq_smul]
      · rw [← hσ, ← hy]
        rfl
  · rintro ⟨g, hg, y, hy, hgy⟩
    have h1 : ∀ h ∈ α.sub, g⁻¹ * h * g ∈ β.sub := fun h hh ↦ (hg h).1 hh
    have h2 : ∀ h ∈ β.sub, g⁻¹⁻¹ * h * g⁻¹ ∈ α.sub := fun h hh ↦ (hg _).2 (by
      simpa [mul_assoc] using hh)
    have hy' : g⁻¹ • g • y ∈ β.component := by rwa [inv_smul_smul]
    refine ⟨⟨⟨_, precomp_eq_of_mem h1 hy hgy⟩, ⟨_, precomp_eq_of_mem h2 hgy hy'⟩, ?_, ?_⟩⟩
    · exact Subtype.ext (EquivariantMap.ext fun q ↦
        homogeneousMap_comp_eq_id (by simpa using h1) (by simpa using h2) (by simp) q)
    · exact Subtype.ext (EquivariantMap.ext fun q ↦
        homogeneousMap_comp_eq_id (by simpa using h2) (by simpa using h1) (by simp) q)

/-! ### The group `N_α H` -/

/-- The group `N_α H`: the elements of the normalizer `NH` which map the path component `X^H_α` to
itself (tom Dieck, p. 232). -/
def stabilizer (α : OrbitComponent G X) : Subgroup G where
  carrier := {n | n ∈ Subgroup.normalizer (α.sub : Set G) ∧ ∀ x ∈ α.component,
    n • x ∈ α.component}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, fun x hx ↦ by
    rw [mul_smul]
    exact ha.2 _ (hb.2 x hx)⟩
  one_mem' := ⟨one_mem _, fun x hx ↦ by rwa [one_smul]⟩
  inv_mem' {n} hn := ⟨inv_mem hn.1, fun x hx ↦ by
    have h1 := (mem_component_iff_joinedIn (hn.2 x hx)).1 hx
    refine (mem_component_iff_joinedIn hx).2 ?_
    have h2 := h1.smul_fixedSet (g := n⁻¹) fun k hk ↦
      (Subgroup.mem_normalizer_iff''.1 (inv_mem hn.1) k).1 hk
    rwa [inv_smul_smul] at h2⟩

/-- An element of `NH` which maps one point of `X^H_α` into `X^H_α` lies in `N_α H`. -/
theorem mem_stabilizer_of_mem {α : OrbitComponent G X} {n : G}
    (hn : n ∈ Subgroup.normalizer (α.sub : Set G)) {x : X} (hx : x ∈ α.component)
    (hnx : n • x ∈ α.component) : n ∈ α.stabilizer := by
  refine ⟨hn, fun y hy ↦ (mem_component_iff_joinedIn hnx).2 ?_⟩
  exact ((mem_component_iff_joinedIn hx).1 hy).smul_fixedSet fun k hk ↦
    (Subgroup.mem_normalizer_iff''.1 hn k).1 hk

/-- `H` is contained in `N_α H` and acts trivially on `X^H_α`. -/
theorem sub_le_stabilizer (α : OrbitComponent G X) : α.sub ≤ α.stabilizer := fun h hh ↦
  ⟨Subgroup.le_normalizer hh, fun x hx ↦ by rwa [α.component_subset hx h hh]⟩

/-- **`Aut(α) = N_α H / H`** (tom Dieck, p. 232), for a compact group: the automorphisms of `α` are
the maps `uH ↦ u n⁻¹ H` for `n ∈ N_α H`, and `n`, `m` define the same automorphism exactly when
`n⁻¹ m ∈ H`. -/
theorem exists_iso_homogeneousMap [CompactSpace G] (α : OrbitComponent G X) :
    (∀ e : α ≅ α, ∃ n ∈ α.stabilizer, ∃ hn : ∀ h ∈ α.sub, n * h * n⁻¹ ∈ α.sub,
      e.hom.1 = homogeneousMap α.sub α.sub n hn) ∧
    (∀ n ∈ α.stabilizer, ∃ (hn : ∀ h ∈ α.sub, n * h * n⁻¹ ∈ α.sub) (e : α ≅ α),
      e.hom.1 = homogeneousMap α.sub α.sub n hn) := by
  constructor
  · rintro ⟨⟨σ, hσ⟩, -, -, -⟩
    obtain ⟨n, hn, h, -⟩ := exists_mem_normalizer_of_equivariantMap α.isClosed_sub σ
    have hn' : ∀ h ∈ α.sub, n * h * n⁻¹ ∈ α.sub := fun k hk ↦
      (Subgroup.mem_normalizer_iff.1 hn k).1 hk
    have hσn : σ = homogeneousMap α.sub α.sub n hn' := EquivariantMap.ext fun q ↦ by
      induction q using QuotientGroup.induction_on with
      | H a => rw [h, homogeneousMap_mk]
    obtain ⟨y, hy⟩ := Quotient.exists_rep α.cls
    have h1 : y ((1 : G) : G ⧸ α.sub) ∈ α.component := ⟨y, rfl, hy.symm⟩
    have h2 : n⁻¹ • y ((1 : G) : G ⧸ α.sub) ∈ α.component := by
      refine ⟨y.comp (homogeneousMap _ _ n hn'), ?_, ?_⟩
      · rw [EquivariantMap.comp_apply, homogeneousMap_mk, one_mul, apply_mk_eq_smul]
      · rw [← hσ, hσn, ← hy]
        rfl
    exact ⟨n, inv_mem_iff.1 (mem_stabilizer_of_mem (inv_mem hn) h1 h2), hn', hσn⟩
  · intro n hn
    obtain ⟨y, hy⟩ := α.component_nonempty
    have h0 : ∀ h, h ∈ α.sub ↔ n⁻¹⁻¹ * h * n⁻¹ ∈ α.sub := fun h ↦ by
      rw [inv_inv]
      exact Subgroup.mem_normalizer_iff.1 hn.1 h
    have h1 : ∀ h ∈ α.sub, n * h * n⁻¹ ∈ α.sub := fun h hh ↦ by simpa using (h0 h).1 hh
    have h2 : ∀ h ∈ α.sub, n⁻¹ * h * n ∈ α.sub := fun h hh ↦
      (Subgroup.mem_normalizer_iff''.1 hn.1 h).1 hh
    have hy1 : n⁻¹ • y ∈ α.component := (inv_mem hn).2 y hy
    have h3 := precomp_eq_of_mem (α := α) (β := α) (g := n⁻¹) (by simpa using h1) hy hy1
    have h4 := precomp_eq_of_mem (α := α) (β := α) (g := n) h2 hy (hn.2 y hy)
    refine ⟨h1, ⟨⟨homogeneousMap α.sub α.sub n h1, by simpa using h3⟩, ⟨_, h4⟩, ?_, ?_⟩, rfl⟩
    · exact Subtype.ext (EquivariantMap.ext fun q ↦
        homogeneousMap_comp_eq_id h1 (by simpa using h2) (by simp) q)
    · exact Subtype.ext (EquivariantMap.ext fun q ↦
        homogeneousMap_comp_eq_id (by simpa using h2) h1 (by simp) q)

end OrbitComponent

/-! ### Isomorphism classes -/

/-- The set `Is π₀(G, X)` of isomorphism classes of objects of the component category
(tom Dieck, p. 232). -/
def ComponentClass (G : Type u) [Group G] [TopologicalSpace G] (X : Type v) [TopologicalSpace X]
    [MulAction G X] : Type (max u v) :=
  Quotient (isIsomorphicSetoid (OrbitComponent G X))

namespace ComponentClass

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
  [MulAction G X]

/-- The isomorphism class of an object. -/
def mk (α : OrbitComponent G X) : ComponentClass G X := Quotient.mk _ α

theorem mk_eq_mk_iff {α β : OrbitComponent G X} : mk α = mk β ↔ Nonempty (α ≅ β) :=
  Quotient.eq (r := isIsomorphicSetoid _)

theorem exists_mk_eq (c : ComponentClass G X) : ∃ α, mk α = c := Quotient.exists_rep c

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- The class of a point `x ∈ X^H`. -/
def ofPoint (H : Subgroup G) (hH : IsClosed (H : Set G)) {x : X} (hx : x ∈ fixedSet H X) :
    ComponentClass G X :=
  mk (.ofPoint H hH hx)

/-- The classes of `x ∈ X^H` and `y ∈ X^K` agree when `H = g K g⁻¹` and `x`, `g y` are joined by a
path in `X^H` for some `g`. -/
theorem ofPoint_eq_ofPoint_iff {H K : Subgroup G} {hH : IsClosed (H : Set G)}
    {hK : IsClosed (K : Set G)} {x y : X} {hx : x ∈ fixedSet H X} {hy : y ∈ fixedSet K X} :
    ofPoint H hH hx = ofPoint K hK hy ↔
      ∃ g : G, (∀ h, h ∈ H ↔ g⁻¹ * h * g ∈ K) ∧ JoinedIn (fixedSet H X) x (g • y) := by
  rw [ofPoint, ofPoint, mk_eq_mk_iff, OrbitComponent.nonempty_iso_iff]
  refine exists_congr fun g ↦ and_congr_right fun hg ↦ ?_
  have hg : ∀ h, h ∈ H ↔ g⁻¹ * h * g ∈ K := hg
  rw [OrbitComponent.component_ofPoint, OrbitComponent.component_ofPoint]
  constructor
  · rintro ⟨z, hz, hgz⟩
    exact JoinedIn.trans hgz (hz.smul_fixedSet fun k hk ↦ (hg k).1 hk).symm
  · exact fun h ↦ ⟨y, JoinedIn.refl hy, h⟩

theorem exists_eq_ofPoint (c : ComponentClass G X) :
    ∃ (H : Subgroup G) (hH : IsClosed (H : Set G)) (x : X) (hx : x ∈ fixedSet H X),
      c = ofPoint H hH hx := by
  obtain ⟨α, rfl⟩ := exists_mk_eq c
  obtain ⟨x, hx, h⟩ := α.exists_eq_ofPoint
  exact ⟨α.sub, α.isClosed_sub, x, hx, congrArg mk h⟩

/-- Moving the point by `g` and along paths does not change the class. -/
theorem ofPoint_eq_of_smul {H K : Subgroup G} {hH : IsClosed (H : Set G)}
    {hK : IsClosed (K : Set G)} {x y : X} {hx : x ∈ fixedSet H X} {hy : y ∈ fixedSet K X} (g : G)
    (hg : ∀ h, h ∈ H ↔ g⁻¹ * h * g ∈ K) (h : x = g • y) :
    ofPoint H hH hx = ofPoint K hK hy :=
  ofPoint_eq_ofPoint_iff.2 ⟨g, hg, h ▸ JoinedIn.refl hx⟩

/-- The conjugacy class of the subgroup `H` of an object `G/H → X`. -/
def orbitType (c : ComponentClass G X) : OrbitType G :=
  Quotient.lift (fun α : OrbitComponent G X ↦ OrbitType.mk α.sub) (fun α β h ↦ by
    obtain ⟨g, hg, -⟩ := OrbitComponent.nonempty_iso_iff.1 h
    refine OrbitType.mk_eq_mk_iff.2 (Subgroup.isConjugate_symm ⟨g, ?_⟩)
    ext a
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv]
    exact (hg a).symm) c

theorem orbitType_ofPoint {H : Subgroup G} {hH : IsClosed (H : Set G)} {x : X}
    {hx : x ∈ fixedSet H X} : (ofPoint H hH hx).orbitType = OrbitType.mk H := rfl

end ComponentClass

end TopComb
