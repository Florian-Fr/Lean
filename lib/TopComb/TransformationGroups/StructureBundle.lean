module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Algebra.MulAction

/-!
# Bundles with a structure group

Fiber bundles with structure group of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), Chapter II, Section 1.

A chart of a map `p : X → B` with fiber `F` (`TopComb.BundleChart F p`) is a homeomorphism
`φ : F × U ≅ p⁻¹(U)` over an open set `U ⊆ B` commuting with the projections to `U`. For a right
action `r : F → K → F` of a topological group `K` on `F`, `TopComb.IsStructureBundle r p Φ` says
that the set `Φ` of charts satisfies Bredon's conditions (1)–(4): every point of `B` lies in the
domain of a chart of `Φ`, restrictions of charts of `Φ` to open sets are in `Φ`, and two charts
`φ, ψ ∈ Φ` over the same `U` differ by a map `θ : U → K`, `ψ(f, u) = φ(f θ(u), u)`. The book also
asks for maximality (condition (5)); every collection satisfying (1)–(4) lies in a unique maximal
one when `K` acts effectively, and no statement here depends on that choice, so `Φ` is not
required to be maximal. The right action is a function `r`; effectiveness is not assumed (it
makes `θ` unique). A principal `K`-bundle (`TopComb.IsPrincipalBundle`) is the case `F = K` with
`r k k' = k k'`.

* `TopComb.IsStructureBundle.exists_transition_inter`: transition functions over the
  intersection of the domains of two charts.
* `TopComb.IsStructureBundle.chartSMul`: an action of a group `G` on `F` commuting with the
  structure group gives an action on `X` making each chart equivariant
  (`chartSMul_chart`, `chartSMul_unique`, `continuous_chartSMul`), Theorem II.1.1 of the book.
* `TopComb.BundleChart.IsEquivariant`, `TopComb.HasEquivariantCharts`: for a principal bundle
  with an action of `K` on `X`, charts with `φ(g k, u) = g φ(k, u)`. If every point of `B` lies in
  the domain of such a chart, the equivariant charts form a principal bundle
  (`HasEquivariantCharts.isPrincipalBundle`), the action is free with orbits the fibers of `p`,
  and `p` induces a homeomorphism `X / K ≅ B` (`HasEquivariantCharts.orbitHomeomorph`):
  Corollary II.1.2 of the book.
-/

@[expose] public section

noncomputable section

open Set Topology Function

namespace TopComb

/-! ### Charts -/

variable {F X B : Type*} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace B]

/-- A chart of `p : X → B` with fiber `F`: a homeomorphism `φ : F × U ≅ p⁻¹(U)` for an open set
`U ⊆ B` (the domain `φ.base`) with `p (φ (f, u)) = u`. -/
structure BundleChart (F : Type*) [TopologicalSpace F] (p : X → B) where
  /-- The open set `U` over which the chart is defined. -/
  base : Set B
  isOpen_base : IsOpen base
  /-- The homeomorphism `F × U ≅ p⁻¹(U)`. -/
  toHomeomorph : F × base ≃ₜ p ⁻¹' base
  proj_toHomeomorph : ∀ z, p (toHomeomorph z) = z.2

namespace BundleChart

variable {p : X → B}

/-- The chart as a map `F × U → X`. -/
@[coe] def toFun (φ : BundleChart F p) (z : F × φ.base) : X :=
  (φ.toHomeomorph z : X)

instance : CoeFun (BundleChart F p) fun φ => F × φ.base → X :=
  ⟨toFun⟩

variable (φ : BundleChart F p)

theorem coe_apply (z : F × φ.base) : φ z = (φ.toHomeomorph z : X) :=
  rfl

theorem proj_apply (z : F × φ.base) : p (φ z) = z.2 :=
  φ.proj_toHomeomorph z

theorem continuous_apply : Continuous fun z : F × φ.base => φ z :=
  continuous_subtype_val.comp φ.toHomeomorph.continuous

theorem apply_injective : Injective fun z : F × φ.base => φ z :=
  Subtype.val_injective.comp φ.toHomeomorph.injective

/-- The inverse of a chart at a point `x` with `p x ∈ U`. -/
def inv (x : X) (hx : p x ∈ φ.base) : F × φ.base :=
  φ.toHomeomorph.symm ⟨x, hx⟩

@[simp]
theorem apply_inv (x : X) (hx : p x ∈ φ.base) : φ (φ.inv x hx) = x := by
  simp [coe_apply, inv]

theorem apply_mem (z : F × φ.base) : p (φ z) ∈ φ.base := by
  rw [φ.proj_apply]; exact z.2.2

theorem inv_eq_iff {x : X} (hx : p x ∈ φ.base) {z : F × φ.base} : φ.inv x hx = z ↔ φ z = x := by
  constructor
  · rintro rfl; exact φ.apply_inv x hx
  · intro h
    apply φ.apply_injective
    simp only [apply_inv, h]

@[simp]
theorem inv_apply (z : F × φ.base) (h : p (φ z) ∈ φ.base) : φ.inv (φ z) h = z :=
  (φ.inv_eq_iff h).2 rfl

theorem coe_inv_snd (x : X) (hx : p x ∈ φ.base) : ((φ.inv x hx).2 : B) = p x := by
  conv_rhs => rw [← φ.apply_inv x hx]
  rw [φ.proj_apply]

/-- Every point of `p⁻¹(U)` is a value of the chart. -/
theorem exists_apply_eq (x : X) (hx : p x ∈ φ.base) : ∃ z, φ z = x :=
  ⟨_, φ.apply_inv x hx⟩

theorem continuous_inv : Continuous fun x : p ⁻¹' φ.base => φ.inv x x.2 :=
  φ.toHomeomorph.symm.continuous

/-- The chart `F × V ≅ p⁻¹(V)` obtained by restricting `φ` to an open set `V ⊆ U`. -/
def restrict (V : Set B) (hV : IsOpen V) (hVU : V ⊆ φ.base) : BundleChart F p where
  base := V
  isOpen_base := hV
  toHomeomorph :=
    { toFun := fun z => ⟨φ (z.1, inclusion hVU z.2), by
        rw [mem_preimage, φ.proj_apply]; exact z.2.2⟩
      invFun := fun x => ((φ.inv x (hVU x.2)).1,
        ⟨(φ.inv x (hVU x.2)).2, by rw [coe_inv_snd]; exact x.2⟩)
      left_inv := fun z => by
        ext
        · simp only [inv_apply]
        · simp only [inv_apply]
      right_inv := fun x => by
        ext
        simp only
        conv_rhs => rw [← φ.apply_inv x (hVU x.2)]
      continuous_toFun := by
        refine Continuous.subtype_mk (φ.continuous_apply.comp ?_) _
        exact continuous_fst.prodMk ((continuous_inclusion hVU).comp continuous_snd)
      continuous_invFun := by
        have h : Continuous fun x : p ⁻¹' V => φ.inv x (hVU x.2) :=
          φ.continuous_inv.comp (continuous_inclusion (preimage_mono hVU))
        exact (continuous_fst.comp h).prodMk
          ((continuous_subtype_val.comp (continuous_snd.comp h)).subtype_mk _) }
  proj_toHomeomorph z := φ.proj_apply _

@[simp]
theorem restrict_base (V : Set B) (hV : IsOpen V) (hVU : V ⊆ φ.base) :
    (φ.restrict V hV hVU).base = V :=
  rfl

theorem restrict_apply (V : Set B) (hV : IsOpen V) (hVU : V ⊆ φ.base)
    (z : F × (φ.restrict V hV hVU).base) :
    φ.restrict V hV hVU z = φ (z.1, ⟨z.2, hVU z.2.2⟩) :=
  rfl

theorem section_mem {S : Set B} (hS : S ⊆ φ.base) (s : {s : C(S, X) // ∀ b, p (s b) = b})
    (b : S) : p (s.1 b) ∈ φ.base := by
  rw [s.2 b]; exact hS b.2

/-- Over a subset `S` of the domain of a chart, the sections of `p` correspond to the maps
`S → F`: a section `s` goes to the first coordinate of `φ⁻¹ ∘ s`. -/
def sectionEquiv (S : Set B) (hS : S ⊆ φ.base) :
    {s : C(S, X) // ∀ b, p (s b) = b} ≃ C(S, F) where
  toFun s := ⟨fun b => (φ.inv (s.1 b) (φ.section_mem hS s b)).1,
    continuous_fst.comp (φ.continuous_inv.comp
      (f := fun b : S => (⟨s.1 b, φ.section_mem hS s b⟩ : ↥(p ⁻¹' φ.base)))
      (s.1.continuous.subtype_mk _))⟩
  invFun f := ⟨⟨fun b => φ (f b, inclusion hS b),
    φ.continuous_apply.comp (f.continuous.prodMk (continuous_inclusion hS))⟩,
    fun b => φ.proj_apply _⟩
  left_inv s := Subtype.ext <| ContinuousMap.ext fun b => by
    have h2 : inclusion hS b = (φ.inv (s.1 b) (φ.section_mem hS s b)).2 := by
      ext; rw [φ.coe_inv_snd, s.2 b]
    show φ ((φ.inv (s.1 b) (φ.section_mem hS s b)).1, inclusion hS b) = s.1 b
    rw [h2, Prod.mk.eta, φ.apply_inv]
  right_inv f := ContinuousMap.ext fun b => congrArg Prod.fst (φ.inv_apply _ _)

theorem sectionEquiv_symm_apply (S : Set B) (hS : S ⊆ φ.base) (f : C(S, F)) (b : S) :
    (((φ.sectionEquiv S hS).symm f).1 : S → X) b = φ (f b, inclusion hS b) := by
  rfl

end BundleChart

/-- A map is continuous if each point has an open neighborhood on which it is continuous. -/
theorem continuous_of_forall_isOpen {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} (h : ∀ y, ∃ s : Set Y, IsOpen s ∧ y ∈ s ∧ Continuous (s.domRestrict f)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨s, hs, hy, hc⟩ := h y
  exact (continuousOn_iff_continuous_domRestrict.2 hc).continuousAt (hs.mem_nhds hy)

/-- The homeomorphism `X / G ≅ B` induced by a quotient map `p : X → B` whose fibers are the
orbits of an action of `G` on `X`. -/
def orbitHomeomorphOfIsQuotientMap {G : Type*} [Group G] [MulAction G X] {p : X → B}
    (hp : IsQuotientMap p) (hinv : ∀ (g : G) (x : X), p (g • x) = p x)
    (hfib : ∀ x y : X, p x = p y → ∃ g : G, g • x = y) :
    MulAction.orbitRel.Quotient G X ≃ₜ B where
  toFun := Quotient.lift p fun _ _ ⟨g, hg⟩ => hg ▸ hinv g _
  invFun b := Quotient.mk _ (surjInv hp.surjective b)
  left_inv q := Quotient.inductionOn q fun x =>
    Quotient.sound (hfib _ _ (surjInv_eq hp.surjective (p x)).symm)
  right_inv b := surjInv_eq hp.surjective b
  continuous_toFun := continuous_quot_lift _ hp.continuous
  continuous_invFun := by
    rw [hp.continuous_iff]
    exact continuous_quot_mk.congr fun x =>
      (Quotient.sound (hfib _ _ (surjInv_eq hp.surjective (p x)).symm)).symm

theorem orbitHomeomorphOfIsQuotientMap_mk {G : Type*} [Group G] [MulAction G X] {p : X → B}
    (hp : IsQuotientMap p) (hinv : ∀ (g : G) (x : X), p (g • x) = p x)
    (hfib : ∀ x y : X, p x = p y → ∃ g : G, g • x = y) (x : X) :
    orbitHomeomorphOfIsQuotientMap hp hinv hfib (Quotient.mk _ x) = p x :=
  rfl

/-! ### Bundles with structure group -/

variable {K : Type*} [TopologicalSpace K]

/-- **Bundles with fiber `F` and structure group `K`** (Bredon, *Introduction to Compact
Transformation Groups*, Section II.1 (p. 71)). For a right action `r : F → K → F`
(`r f k = f k`), the map `p : X → B` with the set `Φ` of charts satisfies the conditions
(1)–(4) of the book: `p` is continuous, every point of `B` lies in the domain of a chart of `Φ`,
the restriction of a chart of `Φ` to an open subset of its domain is in `Φ`, and two charts
`φ, ψ ∈ Φ` over `U` satisfy `ψ(f, u) = φ(f θ(u), u)` for a map `θ : U → K` (the transition
function). Each chart commutes with the projections to its domain by definition of
`BundleChart`. The maximality (5) of the book is not imposed. -/
structure IsStructureBundle (r : F → K → F) (p : X → B) (Φ : Set (BundleChart F p)) : Prop where
  continuous_proj : Continuous p
  exists_mem : ∀ b : B, ∃ φ ∈ Φ, b ∈ φ.base
  restrict_mem : ∀ φ ∈ Φ, ∀ (V : Set B) (hV : IsOpen V) (hVU : V ⊆ φ.base),
    φ.restrict V hV hVU ∈ Φ
  exists_transition : ∀ φ ∈ Φ, ∀ ψ ∈ Φ, ∀ h : φ.base = ψ.base,
    ∃ θ : C(ψ.base, K), ∀ (f : F) (u : ψ.base), ψ (f, u) = φ (r f (θ u), inclusion h.ge u)

/-- **Principal bundles** (Bredon, *Introduction to Compact Transformation Groups*, Section II.1
(p. 72)): bundles with fiber `K` and structure group `K` acting by right translation. -/
abbrev IsPrincipalBundle [Mul K] (p : X → B) (Φ : Set (BundleChart K p)) : Prop :=
  IsStructureBundle (fun k k' : K => k * k') p Φ

namespace IsStructureBundle

variable {r : F → K → F} {p : X → B} {Φ : Set (BundleChart F p)}

/-- Two charts of a bundle with structure group differ over the intersection of their domains by
a transition function. -/
theorem exists_transition_inter (hΦ : IsStructureBundle r p Φ) {φ ψ : BundleChart F p}
    (hφ : φ ∈ Φ) (hψ : ψ ∈ Φ) :
    ∃ θ : C(↥(φ.base ∩ ψ.base), K), ∀ (f : F) (u : ↥(φ.base ∩ ψ.base)),
      ψ (f, ⟨u, u.2.2⟩) = φ (r f (θ u), ⟨u, u.2.1⟩) := by
  have hW := φ.isOpen_base.inter ψ.isOpen_base
  obtain ⟨θ, hθ⟩ := hΦ.exists_transition _ (hΦ.restrict_mem φ hφ _ hW inter_subset_left) _
    (hΦ.restrict_mem ψ hψ _ hW inter_subset_right) rfl
  exact ⟨θ, fun f u => hθ f u⟩

/-- At a point in the domains of two charts, the charts differ by an element of `K`. -/
theorem exists_eq_chart (hΦ : IsStructureBundle r p Φ) {φ ψ : BundleChart F p} (hφ : φ ∈ Φ)
    (hψ : ψ ∈ Φ) (u : ψ.base) (hu : (u : B) ∈ φ.base) :
    ∃ k : K, ∀ f : F, ψ (f, u) = φ (r f k, ⟨u, hu⟩) := by
  obtain ⟨θ, hθ⟩ := hΦ.exists_transition_inter hφ hψ
  exact ⟨θ ⟨u, hu, u.2⟩, fun f => hθ f ⟨u, hu, u.2⟩⟩

/-- The projection of a bundle with structure group is an open map. -/
theorem isOpenMap (hΦ : IsStructureBundle r p Φ) : IsOpenMap p := by
  classical
  refine IsOpenMap.of_sections fun x => ?_
  obtain ⟨φ, -, hx⟩ := hΦ.exists_mem (p x)
  let σ : B → X := fun b =>
    if hb : b ∈ φ.base then φ ((φ.inv x hx).1, ⟨b, hb⟩) else
      if hb' : ∃ y, p y = b then hb'.choose else x
  have h2 : (⟨p x, hx⟩ : φ.base) = (φ.inv x hx).2 := by ext; rw [φ.coe_inv_snd]
  refine ⟨σ, ?_, ?_, fun b => ?_⟩
  · refine ContinuousOn.continuousAt ?_ (φ.isOpen_base.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    have : φ.base.domRestrict σ = fun b : φ.base => φ ((φ.inv x hx).1, b) := by
      funext b; simp [σ, b.2]
    rw [this]
    exact φ.continuous_apply.comp (continuous_const.prodMk continuous_id)
  · simp only [σ, hx, ↓reduceDIte, h2, Prod.mk.eta, φ.apply_inv]
  · simp only [σ]
    split_ifs with hb hb'
    · exact φ.proj_apply _
    · exact hb'.choose_spec
    · obtain ⟨φ', -, hb''⟩ := hΦ.exists_mem b
      exact absurd ⟨φ' ((φ.inv x hx).1, ⟨b, hb''⟩), φ'.proj_apply _⟩ hb'

/-- The projection of a bundle with nonempty fiber is surjective. -/
theorem surjective [Nonempty F] (hΦ : IsStructureBundle r p Φ) : Surjective p := fun b => by
  obtain ⟨φ, -, hb⟩ := hΦ.exists_mem b
  exact ⟨φ (Classical.arbitrary F, ⟨b, hb⟩), φ.proj_apply _⟩

theorem isOpenQuotientMap [Nonempty F] (hΦ : IsStructureBundle r p Φ) : IsOpenQuotientMap p :=
  ⟨hΦ.surjective, hΦ.continuous_proj, hΦ.isOpenMap⟩

/-! ### Theorem II.1.1 -/

section Action

variable {G : Type*} [Group G] [MulAction G F]

/-- The chart through which `chartSMul` is defined at `x`. -/
def chartAt (hΦ : IsStructureBundle r p Φ) (x : X) : BundleChart F p :=
  (hΦ.exists_mem (p x)).choose

theorem chartAt_mem (hΦ : IsStructureBundle r p Φ) (x : X) : hΦ.chartAt x ∈ Φ :=
  (hΦ.exists_mem (p x)).choose_spec.1

theorem mem_chartAt_base (hΦ : IsStructureBundle r p Φ) (x : X) :
    p x ∈ (hΦ.chartAt x).base :=
  (hΦ.exists_mem (p x)).choose_spec.2

/-- The action of `G` on `X` defined through the charts of a bundle with structure group
(Theorem II.1.1 of Bredon, *Introduction to Compact Transformation Groups*). -/
def chartSMul (hΦ : IsStructureBundle r p Φ) (g : G) (x : X) : X :=
  hΦ.chartAt x (g • (( hΦ.chartAt x).inv x (hΦ.mem_chartAt_base x)).1,
    ((hΦ.chartAt x).inv x (hΦ.mem_chartAt_base x)).2)

/-- `chartSMul` is the only family of maps making each chart equivariant. -/
theorem chartSMul_unique (hΦ : IsStructureBundle r p Φ) (a : G → X → X)
    (ha : ∀ φ ∈ Φ, ∀ (g : G) (f : F) (u : φ.base), a g (φ (f, u)) = φ (g • f, u)) :
    a = hΦ.chartSMul := by
  funext g x
  conv_lhs => rw [← (hΦ.chartAt x).apply_inv x (hΦ.mem_chartAt_base x)]
  exact ha _ (hΦ.chartAt_mem x) g _ _

theorem proj_chartSMul (hΦ : IsStructureBundle r p Φ) (g : G) (x : X) :
    p (hΦ.chartSMul g x) = p x := by
  rw [chartSMul, (hΦ.chartAt x).proj_apply, BundleChart.coe_inv_snd]

theorem one_chartSMul (hΦ : IsStructureBundle r p Φ) (x : X) : hΦ.chartSMul (1 : G) x = x := by
  rw [chartSMul, one_smul, Prod.mk.eta, BundleChart.apply_inv]

variable (hcomm : ∀ (g : G) (f : F) (k : K), r (g • f) k = g • r f k)
include hcomm

/-- Each chart is equivariant for `chartSMul`. -/
theorem chartSMul_chart (hΦ : IsStructureBundle r p Φ) {φ : BundleChart F p} (hφ : φ ∈ Φ)
    (g : G) (f : F) (u : φ.base) : hΦ.chartSMul g (φ (f, u)) = φ (g • f, u) := by
  set x := φ (f, u)
  set ψ := hΦ.chartAt x
  have hx := hΦ.mem_chartAt_base x
  set z := ψ.inv x hx
  have hzu : (z.2 : B) ∈ φ.base := by rw [ψ.coe_inv_snd, φ.proj_apply]; exact u.2
  obtain ⟨k, hk⟩ := hΦ.exists_eq_chart hφ (hΦ.chartAt_mem x) z.2 hzu
  have hzu' : (⟨z.2, hzu⟩ : φ.base) = u := by
    ext; rw [ψ.coe_inv_snd, φ.proj_apply]
  have hz : ψ z = x := ψ.apply_inv x hx
  have hf : r z.1 k = f := by
    have h1 := hk z.1
    rw [hzu'] at h1
    have h2 : ψ z = φ (r z.1 k, u) := h1
    rw [hz] at h2
    exact (congrArg Prod.fst (φ.apply_injective h2)).symm
  show ψ (g • z.1, z.2) = _
  rw [hk, hcomm, hf, hzu']

theorem mul_chartSMul (hΦ : IsStructureBundle r p Φ) (g h : G) (x : X) :
    hΦ.chartSMul (g * h) x = hΦ.chartSMul g (hΦ.chartSMul h x) := by
  have hx := (hΦ.chartAt x).apply_inv x (hΦ.mem_chartAt_base x)
  conv_lhs => rw [← hx]
  conv_rhs => rw [← hx]
  rw [hΦ.chartSMul_chart hcomm (hΦ.chartAt_mem x), hΦ.chartSMul_chart hcomm (hΦ.chartAt_mem x),
    hΦ.chartSMul_chart hcomm (hΦ.chartAt_mem x), mul_smul]

/-- When `G` acts transitively on `F`, the fibers of `p` are the orbits of `chartSMul`. -/
theorem exists_chartSMul_eq (hΦ : IsStructureBundle r p Φ)
    (htrans : ∀ f f' : F, ∃ g : G, g • f = f') {x y : X} (hxy : p x = p y) :
    ∃ g : G, hΦ.chartSMul g x = y := by
  obtain ⟨φ, hφ, hx⟩ := hΦ.exists_mem (p x)
  obtain ⟨z, rfl⟩ := φ.exists_apply_eq x hx
  obtain ⟨z', rfl⟩ := φ.exists_apply_eq y (hxy ▸ hx)
  have h2 : z.2 = z'.2 := by
    ext; rw [← φ.proj_apply, ← φ.proj_apply, hxy]
  obtain ⟨g, hg⟩ := htrans z.1 z'.1
  refine ⟨g, ?_⟩
  rw [← Prod.mk.eta (p := z), hΦ.chartSMul_chart hcomm hφ, hg, h2]

/-- The action of Theorem II.1.1 as a `MulAction`. -/
abbrev mulAction (hΦ : IsStructureBundle r p Φ) : MulAction G X where
  smul := hΦ.chartSMul
  one_smul := hΦ.one_chartSMul
  mul_smul := hΦ.mul_chartSMul hcomm

theorem continuous_chartSMul [TopologicalSpace G] [ContinuousSMul G F]
    (hΦ : IsStructureBundle r p Φ) :
    Continuous fun q : G × X => hΦ.chartSMul q.1 q.2 := by
  refine continuous_of_forall_isOpen fun q => ?_
  obtain ⟨φ, hφ, hq⟩ := hΦ.exists_mem (p q.2)
  refine ⟨(univ : Set G) ×ˢ (p ⁻¹' φ.base),
    isOpen_univ.prod (φ.isOpen_base.preimage hΦ.continuous_proj), ⟨trivial, hq⟩, ?_⟩
  have hc : Continuous fun w : ↥((univ : Set G) ×ˢ (p ⁻¹' φ.base)) =>
      φ.inv w.1.2 (show p w.1.2 ∈ φ.base from w.2.2) :=
    φ.continuous_inv.comp (f := fun w : ↥((univ : Set G) ×ˢ (p ⁻¹' φ.base)) =>
      (⟨w.1.2, w.2.2⟩ : ↥(p ⁻¹' φ.base)))
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun w => w.2.2)
  have heq :
      ((univ : Set G) ×ˢ (p ⁻¹' φ.base)).domRestrict (fun q : G × X => hΦ.chartSMul q.1 q.2) =
      fun w => φ (w.1.1 • (φ.inv w.1.2 (show p w.1.2 ∈ φ.base from w.2.2)).1,
        (φ.inv w.1.2 (show p w.1.2 ∈ φ.base from w.2.2)).2) := by
    funext w
    simp only [domRestrict_apply]
    conv_lhs => rw [← φ.apply_inv w.1.2 (show p w.1.2 ∈ φ.base from w.2.2)]
    exact hΦ.chartSMul_chart hcomm hφ _ _ _
  rw [heq]
  exact φ.continuous_apply.comp
    (((continuous_fst.comp continuous_subtype_val).smul (continuous_fst.comp hc)).prodMk
      (continuous_snd.comp hc))

theorem continuousSMul_mulAction [TopologicalSpace G] [ContinuousSMul G F]
    (hΦ : IsStructureBundle r p Φ) :
    letI := hΦ.mulAction hcomm
    ContinuousSMul G X :=
  letI := hΦ.mulAction hcomm
  ⟨hΦ.continuous_chartSMul hcomm⟩

end Action

end IsStructureBundle

/-! ### Principal bundles and free actions -/

section Principal

variable [Group K] {p : X → B} [MulAction K X]

/-- A chart `φ : K × U ≅ p⁻¹(U)` of a principal bundle is equivariant for an action of `K` on `X`
when `φ(g k, u) = g φ(k, u)`: the action is left translation in the fibers. -/
def BundleChart.IsEquivariant (φ : BundleChart K p) : Prop :=
  ∀ (g k : K) (u : φ.base), φ (g * k, u) = g • φ (k, u)

theorem BundleChart.IsEquivariant.restrict {φ : BundleChart K p} (hφ : φ.IsEquivariant)
    (V : Set B) (hV : IsOpen V) (hVU : V ⊆ φ.base) : (φ.restrict V hV hVU).IsEquivariant :=
  fun g k _ => hφ g k _

theorem BundleChart.IsEquivariant.apply_eq {φ : BundleChart K p} (hφ : φ.IsEquivariant) (k : K)
    (u : φ.base) : φ (k, u) = k • φ (1, u) := by
  simpa using hφ k 1 u

variable (K p) in
/-- The map `p : X → B` is continuous and every point of `B` lies in the domain of an equivariant
chart `K × U ≅ p⁻¹(U)`: with these charts, `p` is a principal `K`-bundle whose action of
Corollary II.1.2 of Bredon, *Introduction to Compact Transformation Groups* is the given
action. -/
structure HasEquivariantCharts : Prop where
  continuous_proj : Continuous p
  exists_chart : ∀ b : B, ∃ φ : BundleChart K p, φ.IsEquivariant ∧ b ∈ φ.base

namespace HasEquivariantCharts

variable (h : HasEquivariantCharts K p)
include h

/-- The equivariant charts form a principal bundle. -/
theorem isPrincipalBundle : IsPrincipalBundle p {φ : BundleChart K p | φ.IsEquivariant} where
  continuous_proj := h.continuous_proj
  exists_mem b := h.exists_chart b
  restrict_mem φ hφ V hV hVU := BundleChart.IsEquivariant.restrict hφ V hV hVU
  exists_transition φ hφ ψ hψ hb := by
    have hm : ∀ u : ψ.base, p (ψ (1, u)) ∈ φ.base := fun u => by
      rw [ψ.proj_apply]; exact hb.ge u.2
    refine ⟨⟨fun u => (φ.inv (ψ (1, u)) (hm u)).1, ?_⟩, fun k u => ?_⟩
    · exact continuous_fst.comp (φ.continuous_inv.comp
        (f := fun u : ψ.base => (⟨ψ (1, u), hm u⟩ : ↥(p ⁻¹' φ.base)))
        ((ψ.continuous_apply.comp (continuous_const.prodMk continuous_id)).subtype_mk _))
    · have h2 : (φ.inv (ψ (1, u)) (hm u)).2 = inclusion hb.ge u := by
        ext; rw [φ.coe_inv_snd, ψ.proj_apply]
      show ψ (k, u) = φ (k * (φ.inv (ψ (1, u)) (hm u)).1, inclusion hb.ge u)
      rw [hψ.apply_eq, hφ, ← h2, Prod.mk.eta, φ.apply_inv]

theorem proj_smul (g : K) (x : X) : p (g • x) = p x := by
  obtain ⟨φ, hφ, hx⟩ := h.exists_chart (p x)
  conv_lhs => rw [← φ.apply_inv x hx, ← Prod.mk.eta (p := φ.inv x hx), ← hφ]
  rw [φ.proj_apply, φ.coe_inv_snd]

theorem exists_smul_eq {x y : X} (hxy : p x = p y) : ∃ g : K, g • x = y := by
  obtain ⟨φ, hφ, hx⟩ := h.exists_chart (p x)
  obtain ⟨zx, rfl⟩ := φ.exists_apply_eq x hx
  obtain ⟨zy, rfl⟩ := φ.exists_apply_eq y (hxy ▸ hx)
  have h2 : zy.2 = zx.2 := by
    ext; rw [← φ.proj_apply, ← φ.proj_apply, hxy]
  refine ⟨zy.1 * zx.1⁻¹, ?_⟩
  rw [← Prod.mk.eta (p := zx), ← hφ, inv_mul_cancel_right, ← h2]

theorem proj_eq_iff {x y : X} : p x = p y ↔ ∃ g : K, g • x = y :=
  ⟨h.exists_smul_eq, fun ⟨g, hg⟩ => hg ▸ (h.proj_smul g x).symm⟩

/-- The action is free. -/
theorem eq_one_of_smul_eq {g : K} {x : X} (hgx : g • x = x) : g = 1 := by
  obtain ⟨φ, hφ, hx⟩ := h.exists_chart (p x)
  rw [← φ.apply_inv x hx, ← Prod.mk.eta (p := φ.inv x hx), ← hφ] at hgx
  have := congrArg Prod.fst (φ.apply_injective hgx)
  simpa using this

theorem surjective : Surjective p := fun b => by
  obtain ⟨φ, -, hb⟩ := h.exists_chart b
  exact ⟨φ (1, ⟨b, hb⟩), φ.proj_apply _⟩

theorem isOpenMap : IsOpenMap p :=
  h.isPrincipalBundle.isOpenMap

theorem isOpenQuotientMap : IsOpenQuotientMap p :=
  ⟨h.surjective, h.continuous_proj, h.isOpenMap⟩

/-- The homeomorphism `X / K ≅ B` induced by `p` (Corollary II.1.2 of Bredon, *Introduction to
Compact Transformation Groups*). -/
def orbitHomeomorph : MulAction.orbitRel.Quotient K X ≃ₜ B :=
  orbitHomeomorphOfIsQuotientMap h.isOpenQuotientMap.isQuotientMap h.proj_smul
    fun _ _ => h.exists_smul_eq

theorem orbitHomeomorph_mk (x : X) : h.orbitHomeomorph (Quotient.mk _ x) = p x :=
  rfl

end HasEquivariantCharts

/-- A principal bundle whose charts are equivariant for an action of `K` on `X` has equivariant
charts. -/
theorem IsStructureBundle.hasEquivariantCharts {Φ : Set (BundleChart K p)}
    (hΦ : IsPrincipalBundle p Φ) (hX : ∀ φ ∈ Φ, φ.IsEquivariant) : HasEquivariantCharts K p :=
  ⟨hΦ.continuous_proj, fun b =>
    let ⟨φ, hφ, hb⟩ := hΦ.exists_mem b
    ⟨φ, hX φ hφ, hb⟩⟩

end Principal

section PrincipalAction

variable [Group K] {p : X → B} {Φ : Set (BundleChart K p)}

/-- The action of `K` on the total space of a principal `K`-bundle given by left translation in the
fibers (Corollary II.1.2 of Bredon, *Introduction to Compact Transformation Groups*). -/
abbrev IsStructureBundle.principalMulAction (hΦ : IsPrincipalBundle p Φ) : MulAction K X :=
  hΦ.mulAction (G := K) fun g f k => mul_assoc g f k

theorem IsStructureBundle.isEquivariant_principalMulAction (hΦ : IsPrincipalBundle p Φ)
    {φ : BundleChart K p} (hφ : φ ∈ Φ) :
    letI := hΦ.principalMulAction
    φ.IsEquivariant :=
  fun g k u => (hΦ.chartSMul_chart (G := K) (fun g f k => mul_assoc g f k) hφ g k u).symm

end PrincipalAction

end TopComb
