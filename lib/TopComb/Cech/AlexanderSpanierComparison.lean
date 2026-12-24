module

public import TopComb.AlexanderSpanier.RelativeTautness
public import TopComb.Cech.AlexanderSpanierLinked
public import TopComb.CechBorel.InvariantSubspace
public import TopComb.CechBorel.TrivialGroup

/-!
# Čech cohomology is Alexander–Spanier cohomology

For every topological space `X`, every closed set `A ⊆ X`, every module `M` and every degree `n`
the Čech cohomology `Ȟⁿ(X, A; M)` is isomorphic with the Alexander–Spanier cohomology
`H̄ⁿ(X, A; M)`: `TopComb.Cech.relEquivAlexanderSpanier`, and
`TopComb.Cech.equivAlexanderSpanier` for `A = ∅`. No separation property of `X` is assumed. The
isomorphisms are natural for maps of pairs (`relEquivAlexanderSpanier_naturality`,
`equivAlexanderSpanier_naturality`); the connecting maps are treated in
`TopComb.Cech.AlexanderSpanierConnecting`.

**Proof** (C. H. Dowker, *Homology groups of relations*, Ann. of Math. 56 (1952)). For one covering
`𝒰` the double complex of the relation `x ∈ V`, `V ∈ 𝒰`, connects the cocycles of the nerve pair
with the functions of `n + 1` points that are cocycles on the tuples lying in one member of `𝒰`
(`TopComb.Cech.Dowker.double`). A class `x` of Čech cohomology and a function `φ` *correspond*
(`TopComb.Cech.Represents`) if some covering has a cocycle of class `x` linked with `φ`. The
relation is linear and natural. Every class corresponds to a cocycle of the Alexander–Spanier
complex and, as `A` is closed, every relative Alexander–Spanier cocycle vanishes on the tuples of
`A` that are small for a suitable covering, so that it corresponds to a class. Coboundaries
correspond to zero in both directions, so that the relation is the graph of an isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Filter Topology TopComb.CechBorel TopComb.Cech.GCovering TopComb.Cech.Dowker

namespace TopComb.Cech

universe u v

attribute [-instance] PUnit.instSMul_mathlib
attribute [local instance 2000] Prod.mulAction Cech.GCovering.instMulActionVertex

section Covering

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The relation of a covering**: a vertex of the nerve and the points of `D` in this member. -/
def memRel (𝒰 : Covering X) (D : Set X) (w : 𝒰.Vertex × PUnit.{1}) (x : X) : Prop :=
  x ∈ w.1.val ∧ x ∈ D

/-- The parts of the nerve over `D` and over `A ⊆ D` are the complexes of the relation. -/
theorem isDowkerPair_borelNerve (𝒰 : Covering X) {D A : Set X} (hAD : A ⊆ D) :
    IsDowkerPair (memRel 𝒰 D) A (borelNerve 𝒰 D) (borelNerve 𝒰 A) where
  spans_iff := spans_borelNerve.trans
    ⟨fun ⟨x, hx, h⟩ => ⟨x, fun i => ⟨h i, hx⟩⟩, fun ⟨x, h⟩ => ⟨x, (h 0).2, fun i => (h i).1⟩⟩
  spans_iff_rel := spans_borelNerve.trans
    ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, fun i => ⟨h i, hAD hx⟩⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, fun i => (h i).1⟩⟩

/-- Tuples of points of `D` in one member of the covering are small. -/
theorem small_memRel {𝒰 : Covering X} {D U : Set X} (hU : U ∈ 𝒰.sets) {q : ℕ}
    {v : Fin (q + 1) → X} (h : ∀ j, v j ∈ U) (hD : ∀ j, v j ∈ D) : Small (memRel 𝒰 D) v :=
  ⟨(⟨U, hU, ⟨_, h 0⟩⟩, PUnit.unit), fun j => ⟨h j, hD j⟩⟩

/-- **Coverings by sets with a local property.** -/
theorem exists_covering (P : Set X → Prop) (h : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ P U) :
    ∃ 𝒰 : Covering X, ∀ U ∈ 𝒰.sets, P U :=
  ⟨GCovering.ofSets {U | IsOpen U ∧ P U} (fun _ hU => hU.1) (eq_univ_of_forall fun x =>
    let ⟨U, hU, hx, hP⟩ := h x
    ⟨U, ⟨hU, hP⟩, hx⟩), fun _ hU => hU.2⟩

variable {M : Type*} [AddCommGroup M]

/-- A property of the tuples that are small for a covering holds near the diagonal. -/
theorem eventually_of_small (𝒰 : Covering X) {q : ℕ} {p : (Fin (q + 1) → X) → Prop}
    (h : ∀ v, Small (memRel 𝒰 univ) v → p v) (x : X) : ∀ᶠ v in 𝓝 (fun _ : Fin (q + 1) => x), p v :=
  let ⟨U, hU, hx⟩ := 𝒰.exists_mem x
  AlexanderSpanier.eventually_diagonal_iff.2 ⟨U, 𝒰.isOpen U hU, hx, fun _ hv =>
    h _ (small_memRel hU hv fun _ => trivial)⟩

/-- **A property that holds near the diagonal holds on the small tuples of a covering.** -/
theorem exists_covering_of_eventually {q : ℕ} {p : (Fin (q + 1) → X) → Prop}
    (h : ∀ x, ∀ᶠ v in 𝓝 (fun _ : Fin (q + 1) => x), p v) :
    ∃ 𝒰 : Covering X, ∀ U ∈ 𝒰.sets, ∀ v : Fin (q + 1) → X, (∀ j, v j ∈ U) → p v :=
  exists_covering _ fun x => AlexanderSpanier.eventually_diagonal_iff.1 (h x)

/-- **A function that vanishes near the diagonal of a closed set `A`** vanishes on the tuples of
`A` that are small for a suitable covering. -/
theorem exists_covering_of_vanishesNear {A : Set X} (hA : IsClosed A) {q : ℕ}
    {φ : (Fin (q + 1) → X) → M}
    (h : AlexanderSpanier.VanishesNear (Subtype.val : A → X) φ) :
    ∃ 𝒰 : Covering X, ∀ U ∈ 𝒰.sets, ∀ v : Fin (q + 1) → X, (∀ j, v j ∈ U) → (∀ j, v j ∈ A) →
      φ v = 0 := by
  refine exists_covering _ fun x => ?_
  by_cases hx : x ∈ A
  · obtain ⟨V, hV, hxV, hφ⟩ := AlexanderSpanier.eventually_diagonal_iff.1 (h ⟨x, hx⟩)
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hV
    exact ⟨U, hU, hxV, fun v hv hvA => hφ (fun j => ⟨v j, hvA j⟩) hv⟩
  · exact ⟨Aᶜ, hA.isOpen_compl, hx, fun v hv hvA => absurd (hvA 0) (hv 0)⟩

/-- A property of the members of a covering, passed to a refinement and to small tuples. -/
theorem forall_small_of_refines {𝒰 𝒱 : Covering X} (h𝒱 : 𝒱.Refines 𝒰) {D : Set X} {q : ℕ}
    {p : (Fin q → X) → Prop} (h : ∀ U ∈ 𝒰.sets, ∀ v : Fin q → X, (∀ j, v j ∈ U) → p v)
    (v : Fin q → X) (hv : Small (memRel 𝒱 D) v) : p v :=
  let ⟨w, hw⟩ := hv
  let ⟨U, hU, hVU⟩ := h𝒱 w.1.val w.1.mem
  h U hU v fun j => hVU (hw j).1

end Covering

section Represents

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} {D A : Set X} {D' A' : Set Y} {n : ℕ}

/-- The Čech cohomology of the pair `(D, A)` of subsets of `X`, in the form of the Čech–Borel
cohomology of the trivial group. -/
abbrev tupleCech (D A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) : ModuleCat.{max u v} R :=
  CechBorel.cohomologyIn (G := PUnit.{1}) D A (trivialCoeff PUnit.{1} M) n

/-- The class in `Ȟⁿ_X(D, A; M)` of a cocycle of the nerve pair of a covering. -/
abbrev nerveClass (𝒰 : Covering X)
    (z : cocycles (borelNerve 𝒰 D) (borelNerve 𝒰 A) (trivialCoeff PUnit.{1} M) n) :
    tupleCech D A M n :=
  (CechBorel.toCohomologyIn D A (trivialCoeff PUnit.{1} M) n 𝒰).hom (cocycleClass _ _ _ n z)

/-- **A class of Čech cohomology and a function of `n + 1` points correspond** if, for some
covering, the function is a cocycle on the small tuples of `D` and is linked with a cocycle of the
given class on the nerve pair of the covering. -/
def Represents (hAD : A ⊆ D) (x : tupleCech D A M n) (φ : (Fin (n + 1) → X) → M) : Prop :=
  ∃ (𝒰 : Covering X)
    (z : cocycles (borelNerve 𝒰 D) (borelNerve 𝒰 A) (trivialCoeff PUnit.{1} M) n),
    nerveClass 𝒰 z = x ∧ IsCocycleOn (memRel 𝒰 D) φ ∧ Linked (isDowkerPair_borelNerve 𝒰 hAD) z.1 φ

/-- The pullback of a cocycle of a nerve pair along a projection. -/
abbrev pullCocycle {f : X → Y} {𝒱 : Covering X} {𝒰 : Covering Y} {p : 𝒱.Vertex → 𝒰.Vertex}
    (hp : IsBorelProjection (MonoidHom.id PUnit.{1}) f 𝒱 𝒰 p) (hD : D ⊆ f ⁻¹' D')
    (hA : A ⊆ f ⁻¹' A')
    (z : cocycles (borelNerve 𝒰 D') (borelNerve 𝒰 A') (trivialCoeff PUnit.{1} M) n) :
    cocycles (borelNerve 𝒱 D) (borelNerve 𝒱 A) (trivialCoeff PUnit.{1} M) n :=
  cocyclesMap (MonoidHom.id PUnit.{1}) (Prod.map p (MonoidHom.id PUnit.{1}))
    hp.map_borelVertex_smul (hp.carries hD) (hp.carries hA) LinearMap.id (fun _ _ => rfl) n z

/-- **Linked cochains pull back** along maps and projections. -/
theorem linked_pullCocycle {f : X → Y} {𝒱 : Covering X} {𝒰 : Covering Y}
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsBorelProjection (MonoidHom.id PUnit.{1}) f 𝒱 𝒰 p)
    (hD : D ⊆ f ⁻¹' D') (hA : A ⊆ f ⁻¹' A') (hAD : A ⊆ D) (hAD' : A' ⊆ D')
    {z : cocycles (borelNerve 𝒰 D') (borelNerve 𝒰 A') (trivialCoeff PUnit.{1} M) n}
    {φ : (Fin (n + 1) → Y) → M} (h : Linked (isDowkerPair_borelNerve 𝒰 hAD') z.1 φ) :
    Linked (isDowkerPair_borelNerve 𝒱 hAD) (pullCocycle hp hD hA z).1
      (AlexanderSpanier.pull f φ) :=
  h.comap (g := Prod.map p (MonoidHom.id PUnit.{1})) (f := f)
    (r' := memRel 𝒱 D) (A' := A) (z' := (pullCocycle hp hD hA z).1)
    (fun w _ hx => ⟨hp.isProjectionAlong w.1 hx.1, hD hx.2⟩) (fun _ hx => hA hx) fun _ hu =>
      (value_of_spans _ hu).trans (value_of_spans z.1 ((hp.carries hD).spans hu)).symm

theorem isCocycleOn_pull {f : X → Y} {𝒱 : Covering X} {𝒰 : Covering Y}
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsBorelProjection (MonoidHom.id PUnit.{1}) f 𝒱 𝒰 p)
    (hD : D ⊆ f ⁻¹' D') {φ : (Fin (n + 1) → Y) → M} (h : IsCocycleOn (memRel 𝒰 D') φ) :
    IsCocycleOn (memRel 𝒱 D) (AlexanderSpanier.pull f φ) := fun x hx => by
  rw [AlexanderSpanier.coboundary_pull]
  exact h _ (hx.map (g := fun w => (p w.1, w.2))
    fun w _ hx => ⟨hp.isProjectionAlong w.1 hx.1, hD hx.2⟩)

/-- The class of the pullback of a cocycle to the nerve of a refinement. -/
theorem nerveClass_pullCocycle {𝒰 𝒱 : Covering X} (h : 𝒱.Refines 𝒰) {p : 𝒱.Vertex → 𝒰.Vertex}
    (hp : IsBorelProjection (MonoidHom.id PUnit.{1}) id 𝒱 𝒰 p)
    (z : cocycles (borelNerve 𝒰 D) (borelNerve 𝒰 A) (trivialCoeff PUnit.{1} M) n) :
    nerveClass 𝒱 (pullCocycle hp subset_rfl subset_rfl z) = nerveClass 𝒰 z := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (nerveMap_toCohomologyIn (A := D) (B := A) (ρ := trivialCoeff PUnit.{1} M) (n := n) h hp
      subset_rfl subset_rfl)) (cocycleClass _ _ _ n z)
  refine Eq.trans (congrArg
    (CechBorel.toCohomologyIn D A (trivialCoeff PUnit.{1} M) n 𝒱).hom ?_) e
  exact (tupleCohomologyMap_cocycleClass _ _ _ _ _ _ _ n z).symm

/-- The class of the pullback of a cocycle along a continuous map. -/
theorem nerveClass_pullCocycle_along {f : X → Y} (hf : Continuous f) {𝒱 : Covering X}
    {𝒰 : Covering Y} {p : 𝒱.Vertex → 𝒰.Vertex}
    (hp : IsBorelProjection (MonoidHom.id PUnit.{1}) f 𝒱 𝒰 p) (hD : D ⊆ f ⁻¹' D')
    (hA : A ⊆ f ⁻¹' A')
    (z : cocycles (borelNerve 𝒰 D') (borelNerve 𝒰 A') (trivialCoeff PUnit.{1} M) n) :
    nerveClass 𝒱 (pullCocycle hp hD hA z) =
      (CechBorel.cohomologyInMap (MonoidHom.id PUnit.{1}) hf (fun _ _ => rfl) hD hA
        (CoeffHom.id (trivialCoeff PUnit.{1} M)) n).hom (nerveClass 𝒰 z) := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (CechBorel.toCohomologyIn_cohomologyInMap hf (fun _ _ => rfl) hp hD hA
      (CoeffHom.id (trivialCoeff PUnit.{1} M)) n)) (cocycleClass _ _ _ n z)
  refine Eq.trans (congrArg
    (CechBorel.toCohomologyIn D A (trivialCoeff PUnit.{1} M) n 𝒱).hom ?_) e.symm
  exact (tupleCohomologyMap_cocycleClass _ _ _ _ _ _ _ n z).symm

theorem exists_projection_of_refines {𝒰 𝒱 : Covering X} (h : 𝒱.Refines 𝒰) :
    ∃ p, IsBorelProjection (MonoidHom.id PUnit.{1}) id 𝒱 𝒰 p :=
  ⟨_, isBorelProjection_projection h⟩

variable {hAD : A ⊆ D} {x x' : tupleCech D A M n} {φ φ' : (Fin (n + 1) → X) → M}

/-- **The correspondence is natural.** -/
theorem Represents.comap {f : X → Y} (hf : Continuous f) (hD : D ⊆ f ⁻¹' D') (hA : A ⊆ f ⁻¹' A')
    {hAD' : A' ⊆ D'} {y : tupleCech D' A' M n} {φ : (Fin (n + 1) → Y) → M}
    (h : Represents hAD' y φ) (hAD : A ⊆ D) :
    Represents hAD ((CechBorel.cohomologyInMap (MonoidHom.id PUnit.{1}) hf (fun _ _ => rfl) hD hA
      (CoeffHom.id (trivialCoeff PUnit.{1} M)) n).hom y) (AlexanderSpanier.pull f φ) := by
  obtain ⟨𝒰, z, rfl, hφ, hz⟩ := h
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong (α := MonoidHom.id PUnit.{1}) hf
    (fun _ _ => rfl) 𝒰
  exact ⟨_, pullCocycle hp hD hA z, nerveClass_pullCocycle_along hf hp hD hA z,
    isCocycleOn_pull hp hD hφ, linked_pullCocycle hp hD hA hAD hAD' hz⟩

/-- The correspondence can be tested on every refinement. -/
theorem Represents.exists_refines (h : Represents hAD x φ) (𝒱 : Covering X) :
    ∃ (𝒲 : Covering X)
      (z : cocycles (borelNerve 𝒲 D) (borelNerve 𝒲 A) (trivialCoeff PUnit.{1} M) n),
      𝒲.Refines 𝒱 ∧ nerveClass 𝒲 z = x ∧ IsCocycleOn (memRel 𝒲 D) φ ∧
        Linked (isDowkerPair_borelNerve 𝒲 hAD) z.1 φ := by
  obtain ⟨𝒰, z, rfl, hφ, hz⟩ := h
  obtain ⟨p, hp⟩ := exists_projection_of_refines (inf_refines_right 𝒱 𝒰)
  exact ⟨𝒱.inf 𝒰, pullCocycle hp subset_rfl subset_rfl z, inf_refines_left 𝒱 𝒰,
    nerveClass_pullCocycle (inf_refines_right 𝒱 𝒰) hp z, isCocycleOn_pull hp subset_rfl hφ,
    linked_pullCocycle hp subset_rfl subset_rfl hAD hAD hz⟩

/-- **The correspondence is additive.** -/
theorem Represents.add (h : Represents hAD x φ) (h' : Represents hAD x' φ') :
    Represents hAD (x + x') (φ + φ') := by
  obtain ⟨𝒰, z, hz, hφ, hl⟩ := h
  obtain ⟨𝒲, z', h𝒲, rfl, hφ', hl'⟩ := h'.exists_refines 𝒰
  obtain ⟨p, hp⟩ := exists_projection_of_refines h𝒲
  let z₁ : cocycles (borelNerve 𝒲 D) (borelNerve 𝒲 A) (trivialCoeff PUnit.{1} M) n :=
    pullCocycle hp subset_rfl subset_rfl z
  refine ⟨𝒲, z₁ + z', ?_, fun v hv => ?_,
    (linked_pullCocycle hp subset_rfl subset_rfl hAD hAD hl).add hl'⟩
  · rw [nerveClass, map_add, map_add, ← hz, ← nerveClass_pullCocycle h𝒲 hp z]
    rfl
  · rw [AlexanderSpanier.coboundary_add, Pi.add_apply, hφ' v hv, add_zero]
    exact isCocycleOn_pull hp subset_rfl hφ v hv

/-- **The correspondence is homogeneous.** -/
theorem Represents.smul (s : R) (h : Represents hAD x φ) : Represents hAD (s • x) (s • φ) := by
  obtain ⟨𝒰, z, rfl, hφ, hl⟩ := h
  refine ⟨𝒰, s • z, by rw [nerveClass, map_smul, map_smul], fun v hv => ?_, hl.smul s⟩
  rw [AlexanderSpanier.coboundary_smul, Pi.smul_apply, hφ v hv, smul_zero]

variable (hAD) in
/-- **Every class corresponds to a function.** -/
theorem exists_represents (x : tupleCech D A M n) : ∃ φ, Represents hAD x φ := by
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomologyIn_eq x
  obtain ⟨z, rfl⟩ := exists_cocycleClass y
  obtain ⟨φ, hφ, hl⟩ := exists_linked_left (isDowkerPair_borelNerve 𝒰 hAD) z.1
    (mem_cocycles.1 z.2)
  exact ⟨φ, 𝒰, z, rfl, hφ, hl⟩

variable (hAD) in
/-- **Every function that is a relative cocycle on the small tuples of a covering corresponds to a
class.** -/
theorem exists_represents_of_isCocycleOn {𝒰 : Covering X} (hφ : IsCocycleOn (memRel 𝒰 D) φ)
    (hA : VanishesOn (memRel 𝒰 D) A φ) : ∃ x, Represents hAD x φ :=
  let ⟨z, hz, hl⟩ := exists_linked_right (G := PUnit.{1}) (R := R)
    (isDowkerPair_borelNerve 𝒰 hAD) hφ hA
  ⟨_, 𝒰, ⟨z, mem_cocycles.2 hz⟩, rfl, hφ, hl⟩

/-- **A function that corresponds to zero is a relative coboundary** on the small tuples of a
covering. -/
theorem Represents.exists_eq_coboundary (h : Represents hAD (0 : tupleCech D A M n) φ) :
    ∃ (𝒱 : Covering X) (ψ : (Fin n → X) → M), (n = 0 → ψ = 0) ∧
      (∀ v, Small (memRel 𝒱 D) v → φ v = AlexanderSpanier.coboundary ψ v) ∧
        VanishesOn (memRel 𝒱 D) A ψ := by
  obtain ⟨𝒰, z, hz, -, hl⟩ := h
  obtain ⟨𝒱, h𝒱, hy⟩ := exists_refines_nerveMap_eq_zero _ hz
  have hp := isBorelProjection_projection h𝒱
  have hl' := linked_pullCocycle hp subset_rfl subset_rfl hAD hAD hl
  have hz' : cocycleClass _ _ _ n (pullCocycle hp subset_rfl subset_rfl z) = 0 :=
    (tupleCohomologyMap_cocycleClass _ _ _ _ _ _ _ n z).symm.trans hy
  refine ⟨𝒱, ?_⟩
  cases n with
  | zero =>
    have h₀ := cocycleClass_zero_injective (hz'.trans (map_zero _).symm)
    rw [h₀] at hl'
    refine ⟨0, fun _ => rfl, fun v hv => ?_, fun _ _ _ => rfl⟩
    rw [AlexanderSpanier.coboundary_zero]
    exact hl'.eq_zero_left v hv
  | succ n =>
    obtain ⟨b, hb⟩ := (cocycleClass_succ_eq_zero_iff _).1 hz'
    rw [← hb] at hl'
    obtain ⟨ψ, hψ, e⟩ := hl'.exists_eq_coboundary
    exact ⟨ψ, fun h => absurd h n.succ_ne_zero, e, hψ⟩

/-- **A class that corresponds to a relative coboundary is zero.** -/
theorem Represents.eq_zero (h : Represents hAD x φ) {𝒱 : Covering X} {ψ : (Fin n → X) → M}
    (hψ₀ : n = 0 → ψ = 0)
    (hψ : ∀ v, Small (memRel 𝒱 D) v → φ v = AlexanderSpanier.coboundary ψ v)
    (hψA : VanishesOn (memRel 𝒱 D) A ψ) : x = 0 := by
  obtain ⟨𝒲, z, h𝒲, rfl, -, hl⟩ := h.exists_refines 𝒱
  obtain ⟨p, hp⟩ := exists_projection_of_refines h𝒲
  have hs : ∀ {q : ℕ} {v : Fin q → X}, Small (memRel 𝒲 D) v → Small (memRel 𝒱 D) v :=
    fun ⟨w, hw⟩ => ⟨(p w.1, w.2), fun j => ⟨hp.isProjectionAlong w.1 (hw j).1, (hw j).2⟩⟩
  have hz : cocycleClass _ _ _ n z = 0 := by
    cases n with
    | zero =>
      have : z = 0 := Subtype.ext (hl.eq_zero_right fun v hv => by
        rw [hψ v (hs hv), hψ₀ rfl, AlexanderSpanier.coboundary_zero]
        rfl)
      rw [this, map_zero]
    | succ n =>
      exact (cocycleClass_succ_eq_zero_iff z).2 (hl.exists_coboundary_eq
        (fun v hv hA => hψA v (hs hv) hA) fun v hv => hψ v (hs hv))
  rw [nerveClass, hz, map_zero]

end Represents

section Comparison

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]

/-- The inclusion of a subspace as a continuous map. -/
abbrev subspaceIncl (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

variable (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Relative Alexander–Spanier cohomology of a pair** `(X, A)` of a space and a subset. -/
abbrev PairAlexanderSpanier : Type _ :=
  AlexanderSpanier.RelCohomology M R (subspaceIncl A) n

/-- **The graph of the comparison**: the pairs of a class in Alexander–Spanier cohomology and
a class in Čech cohomology that correspond through a relative cocycle. -/
def comparisonGraph : Submodule R (PairAlexanderSpanier A M n × tupleCech univ A M n) where
  carrier := {y | ∃ (φ : (Fin (n + 1) → X) → M) (h : AlexanderSpanier.IsCocycle φ)
    (hA : AlexanderSpanier.VanishesNear (Subtype.val : A → X) φ),
      AlexanderSpanier.relCls R φ h hA = y.1 ∧ Represents (subset_univ A) y.2 φ}
  add_mem' := by
    rintro _ _ ⟨φ, h, hA, e, hr⟩ ⟨φ', h', hA', e', hr'⟩
    refine ⟨φ + φ', ((AlexanderSpanier.relCocycles M R (subspaceIncl A) n).add_mem
      ⟨h, hA⟩ ⟨h', hA'⟩).1, hA.add hA', ?_, hr.add hr'⟩
    rw [Prod.fst_add, ← e, ← e']
    rfl
  zero_mem' := ⟨0, ((AlexanderSpanier.relCocycles M R (subspaceIncl A) n).zero_mem).1,
    fun _ => EventuallyEq.rfl, rfl, by
      obtain ⟨φ, h⟩ := exists_represents (subset_univ A) (0 : tupleCech univ A M n)
      have := h.smul (0 : R)
      rwa [zero_smul, zero_smul] at this⟩
  smul_mem' := by
    rintro s _ ⟨φ, h, hA, e, hr⟩
    have hm := (AlexanderSpanier.relCocycles M R (subspaceIncl A) n).smul_mem s ⟨h, hA⟩
    refine ⟨s • φ, hm.1, hm.2, ?_, hr.smul s⟩
    rw [Prod.smul_fst, ← e]
    rfl

variable {A M n}

/-- **The function of a class of `Ȟⁿ(X, A; M)` is a relative Alexander–Spanier cocycle.** -/
theorem Represents.isCocycle {x : tupleCech univ A M n} {φ : (Fin (n + 1) → X) → M}
    (h : Represents (subset_univ A) x φ) : AlexanderSpanier.IsCocycle φ ∧
      AlexanderSpanier.VanishesNear (Subtype.val : A → X) φ := by
  obtain ⟨𝒰, z, -, hφ, hl⟩ := h
  refine ⟨eventually_of_small 𝒰 hφ, fun a => ?_⟩
  obtain ⟨U, hU, ha⟩ := 𝒰.exists_mem a.1
  exact AlexanderSpanier.eventually_diagonal_iff.2 ⟨Subtype.val ⁻¹' U,
    (𝒰.isOpen U hU).preimage continuous_subtype_val, ha, fun v hv =>
      hl.vanishesOn _ (small_memRel hU hv fun _ => trivial) fun j => (v j).2⟩

/-- **A relative Alexander–Spanier cocycle of a closed pair corresponds to a class.** -/
theorem exists_represents_of_isCocycle (hA : IsClosed A) {φ : (Fin (n + 1) → X) → M}
    (h : AlexanderSpanier.IsCocycle φ)
    (h' : AlexanderSpanier.VanishesNear (Subtype.val : A → X) φ) :
    ∃ x : tupleCech univ A M n, Represents (subset_univ A) x φ := by
  obtain ⟨𝒰, h𝒰⟩ := exists_covering_of_eventually h
  obtain ⟨𝒱, h𝒱⟩ := exists_covering_of_vanishesNear hA h'
  exact exists_represents_of_isCocycleOn (subset_univ A) (𝒰 := 𝒰.inf 𝒱)
    (forall_small_of_refines (inf_refines_left 𝒰 𝒱) h𝒰)
    (forall_small_of_refines (inf_refines_right 𝒰 𝒱) h𝒱)

/-- **A class that corresponds to a relative Alexander–Spanier coboundary of a closed pair is
zero.** -/
theorem Represents.eq_zero_of_isRelCoboundary (hA : IsClosed A) {x : tupleCech univ A M n}
    {φ : (Fin (n + 1) → X) → M} (h : Represents (subset_univ A) x φ)
    (h' : AlexanderSpanier.IsRelCoboundary (subspaceIncl A) φ) : x = 0 := by
  obtain ⟨ψ, hψ₀, hψ, hψA⟩ := h'
  obtain ⟨𝒰, h𝒰⟩ := exists_covering_of_eventually hψ
  cases n with
  | zero =>
    refine h.eq_zero (𝒱 := 𝒰) hψ₀ (forall_small_of_refines (Refines.refl 𝒰) h𝒰) fun _ _ _ => ?_
    rw [hψ₀ rfl]
    rfl
  | succ n =>
    obtain ⟨𝒱, h𝒱⟩ := exists_covering_of_vanishesNear hA hψA
    exact h.eq_zero (𝒱 := 𝒰.inf 𝒱) hψ₀ (forall_small_of_refines (inf_refines_left 𝒰 𝒱) h𝒰)
      (forall_small_of_refines (inf_refines_right 𝒰 𝒱) h𝒱)

/-- **A function that corresponds to zero is a relative Alexander–Spanier coboundary.** -/
theorem Represents.isRelCoboundary {φ : (Fin (n + 1) → X) → M}
    (h : Represents (subset_univ A) (0 : tupleCech univ A M n) φ) :
    AlexanderSpanier.IsRelCoboundary (subspaceIncl A) φ := by
  obtain ⟨𝒱, ψ, hψ₀, hψ, hψA⟩ := h.exists_eq_coboundary
  refine ⟨ψ, hψ₀, eventually_of_small 𝒱 hψ, fun a => ?_⟩
  cases n with
  | zero =>
    rw [hψ₀ rfl]
    exact EventuallyEq.rfl
  | succ n =>
    obtain ⟨U, hU, ha⟩ := 𝒱.exists_mem a.1
    exact AlexanderSpanier.eventually_diagonal_iff.2 ⟨Subtype.val ⁻¹' U,
      (𝒱.isOpen U hU).preimage continuous_subtype_val, ha, fun v hv =>
        hψA _ (small_memRel hU hv fun _ => trivial) fun j => (v j).2⟩

variable (M n)

theorem bijective_fst_comparisonGraph (hA : IsClosed A) :
    Function.Bijective ((LinearMap.fst R _ _).comp (comparisonGraph A M n).subtype) := by
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun y => ?_⟩
  · rintro ⟨⟨y, x⟩, φ, h, h', e, hr⟩ hy
    obtain rfl : y = 0 := hy
    exact Subtype.ext (Prod.ext rfl (hr.eq_zero_of_isRelCoboundary hA
      ((AlexanderSpanier.relCls_eq_zero_iff R).1 e)))
  · obtain ⟨φ, h, h', rfl⟩ := AlexanderSpanier.exists_relCls R y
    obtain ⟨x, hx⟩ := exists_represents_of_isCocycle hA h h'
    exact ⟨⟨(_, x), φ, h, h', rfl, hx⟩, rfl⟩

theorem bijective_snd_comparisonGraph :
    Function.Bijective ((LinearMap.snd R _ _).comp (comparisonGraph A M n).subtype) := by
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun x => ?_⟩
  · rintro ⟨⟨y, x⟩, φ, h, h', e, hr⟩ hx
    obtain rfl : x = 0 := hx
    refine Subtype.ext (Prod.ext (e.symm.trans ?_) rfl)
    exact (AlexanderSpanier.relCls_eq_zero_iff R).2 hr.isRelCoboundary
  · obtain ⟨φ, hφ⟩ := exists_represents (subset_univ A) x
    exact ⟨⟨(_, x), φ, hφ.isCocycle.1, hφ.isCocycle.2, rfl, hφ⟩, rfl⟩

/-- The comparison with the Čech cohomology in the form of the Čech–Borel cohomology of the trivial
group. -/
def relEquivTupleCech (hA : IsClosed A) :
    PairAlexanderSpanier A M n ≃ₗ[R] tupleCech univ A M n :=
  (LinearEquiv.ofBijective _ (bijective_fst_comparisonGraph M n hA)).symm.trans
    (LinearEquiv.ofBijective _ (bijective_snd_comparisonGraph M n))

variable {M n}

/-- **The comparison isomorphism is given by the correspondence.** -/
theorem relEquivTupleCech_relCls (hA : IsClosed A) {φ : (Fin (n + 1) → X) → M}
    (h : AlexanderSpanier.IsCocycle φ)
    (h' : AlexanderSpanier.VanishesNear (Subtype.val : A → X) φ) {x : tupleCech univ A M n}
    (hx : Represents (subset_univ A) x φ) :
    relEquivTupleCech M n hA (AlexanderSpanier.relCls R φ h h') = x := by
  have e : (LinearEquiv.ofBijective _ (bijective_fst_comparisonGraph M n hA)).symm
      (AlexanderSpanier.relCls R φ h h') =
        ⟨(AlexanderSpanier.relCls R φ h h', x), φ, h, h', rfl, hx⟩ :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [relEquivTupleCech, LinearEquiv.trans_apply, e]
  rfl

end Comparison

section Isomorphisms

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (R : Type v) [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M] {A : Set X} {B : Set Y} {n : ℕ}

theorem vanishesNear_pull {φ : (Fin n → Y) → M} {f : X → Y} (hf : Continuous f)
    (hAB : A ⊆ f ⁻¹' B) (h : AlexanderSpanier.VanishesNear (Subtype.val : B → Y) φ) :
    AlexanderSpanier.VanishesNear (Subtype.val : A → X) (AlexanderSpanier.pull f φ) := fun a =>
  (AlexanderSpanier.tendsto_comp_diagonal
    ((hf.comp continuous_subtype_val).subtype_mk fun a : A => hAB a.2) a).eventually
      (h ⟨f a, hAB a.2⟩)

/-- **The map of relative Alexander–Spanier cohomology** `H̄ⁿ(Y, B; M) → H̄ⁿ(X, A; M)` of a map of
pairs `f : (X, A) → (Y, B)`. -/
def pairAlexanderSpanierMap (f : C(X, Y)) (hAB : A ⊆ f ⁻¹' B) :
    AlexanderSpanier.RelCohomology M R (subspaceIncl B) n →ₗ[R]
      AlexanderSpanier.RelCohomology M R (subspaceIncl A) n :=
  Submodule.mapQ _ _
    { toFun := fun φ => ⟨AlexanderSpanier.pull f φ.1, φ.2.1.pull f.continuous,
        vanishesNear_pull f.continuous hAB φ.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun φ ⟨ψ, h₀, h, hB⟩ =>
      (⟨AlexanderSpanier.pull f ψ, fun hn => by rw [h₀ hn]; rfl, fun x => by
        rw [AlexanderSpanier.coboundary_pull]
        exact (AlexanderSpanier.tendsto_comp_diagonal f.continuous x).eventually (h (f x)),
        vanishesNear_pull f.continuous hAB hB⟩ :
        AlexanderSpanier.IsRelCoboundary (subspaceIncl A) (AlexanderSpanier.pull f φ.1))

@[simp]
theorem pairAlexanderSpanierMap_relCls (f : C(X, Y)) (hAB : A ⊆ f ⁻¹' B) (φ : (Fin (n + 1) → Y) → M)
    (h h') : pairAlexanderSpanierMap R f hAB (AlexanderSpanier.relCls R φ h h') =
      AlexanderSpanier.relCls R (AlexanderSpanier.pull f φ) (h.pull f.continuous)
        (vanishesNear_pull f.continuous hAB h') :=
  rfl

theorem vanishesNear_empty (φ : (Fin n → X) → M) :
    AlexanderSpanier.VanishesNear (Subtype.val : (∅ : Set X) → X) φ :=
  fun a => absurd a.2 (notMem_empty _)

theorem isRelCoboundary_empty_iff {φ : (Fin (n + 1) → X) → M} :
    AlexanderSpanier.IsRelCoboundary (subspaceIncl (∅ : Set X)) φ ↔
      AlexanderSpanier.IsCoboundary φ :=
  ⟨fun ⟨ψ, h₀, h, _⟩ => ⟨ψ, h₀, h⟩, fun ⟨ψ, h₀, h⟩ => ⟨ψ, h₀, h, vanishesNear_empty ψ⟩⟩

variable (X M n) in
/-- **The Alexander–Spanier cohomology of the pair `(X, ∅)`** is that of `X`. -/
def emptyPairEquiv :
    AlexanderSpanier.RelCohomology M R (subspaceIncl (∅ : Set X)) n ≃ₗ[R]
      AlexanderSpanier.Cohomology X M R n :=
  LinearEquiv.ofBijective
    (Submodule.mapQ
      ((AlexanderSpanier.relCoboundaries M R (subspaceIncl (∅ : Set X)) n).comap
        (AlexanderSpanier.relCocycles M R (subspaceIncl (∅ : Set X)) n).subtype)
      ((AlexanderSpanier.coboundaries X M R n).comap
        (AlexanderSpanier.cocycles X M R n).subtype)
      { toFun := fun φ => ⟨φ.1, φ.2.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun φ h => (isRelCoboundary_empty_iff.1 h : AlexanderSpanier.IsCoboundary φ.1))
    ⟨(injective_iff_map_eq_zero _).2 fun c hc => by
      obtain ⟨φ, h, h', rfl⟩ := AlexanderSpanier.exists_relCls R c
      exact (AlexanderSpanier.relCls_eq_zero_iff R).2
        (isRelCoboundary_empty_iff.2 ((AlexanderSpanier.cls_eq_zero_iff R (hφ := h)).1 hc)),
    fun c => by
      obtain ⟨φ, h, rfl⟩ := AlexanderSpanier.exists_cls R c
      exact ⟨AlexanderSpanier.relCls R φ h (vanishesNear_empty φ), rfl⟩⟩

@[simp]
theorem emptyPairEquiv_relCls (φ : (Fin (n + 1) → X) → M) (h h') :
    emptyPairEquiv X R M n (AlexanderSpanier.relCls R φ h h') = AlexanderSpanier.cls R φ h :=
  rfl

theorem emptyPairEquiv_pairAlexanderSpanierMap (f : C(X, Y)) (hAB : (∅ : Set X) ⊆ f ⁻¹' ∅)
    (c : AlexanderSpanier.RelCohomology M R (subspaceIncl (∅ : Set Y)) n) :
    emptyPairEquiv X R M n (pairAlexanderSpanierMap R f hAB c) =
      AlexanderSpanier.map R f (emptyPairEquiv Y R M n c) := by
  obtain ⟨φ, h, h', rfl⟩ := AlexanderSpanier.exists_relCls R c
  rfl

end Isomorphisms

section Theorem

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]
  {A : Set X} {B : Set Y} (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Čech cohomology is Alexander–Spanier cohomology**: for every topological space `X`, every
closed set `A ⊆ X` and every module `M`, `Ȟⁿ(X, A; M) ≅ H̄ⁿ(X, A; M)`. -/
def relEquivAlexanderSpanier (hA : IsClosed A) :
    Cech.cohomology PUnit.{1} X A M n ≃ₗ[R] PairAlexanderSpanier A M n :=
  (trivialGroupIso A M n).symm.toLinearEquiv.trans (relEquivTupleCech M n hA).symm

/-- **Čech cohomology is Alexander–Spanier cohomology**, for a space: for every topological space
`X` and every module `M`, `Ȟⁿ(X; M) ≅ H̄ⁿ(X; M)`. -/
def equivAlexanderSpanier (X : Type u) [TopologicalSpace X] :
    Cech.cohomology PUnit.{1} X ∅ M n ≃ₗ[R] AlexanderSpanier.Cohomology X M R n :=
  (relEquivAlexanderSpanier M n isClosed_empty).trans (emptyPairEquiv X R M n)

variable {M n}

theorem relEquivAlexanderSpanier_trivialGroupIso (hA : IsClosed A) (x : tupleCech univ A M n) :
    relEquivAlexanderSpanier M n hA ((trivialGroupIso A M n).hom.hom x) =
      (relEquivTupleCech M n hA).symm x :=
  congrArg (relEquivTupleCech M n hA).symm
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (trivialGroupIso A M n).hom_inv_id) x)

/-- **The comparison isomorphism on functions**: the class of a relative cocycle `φ` corresponds
to the class of Čech cohomology that corresponds to `φ`. -/
theorem Represents.relEquivAlexanderSpanier (hA : IsClosed A) {x : tupleCech univ A M n}
    {φ : (Fin (n + 1) → X) → M} (h : Represents (subset_univ A) x φ) :
    relEquivAlexanderSpanier M n hA ((trivialGroupIso A M n).hom.hom x) =
      AlexanderSpanier.relCls R φ h.isCocycle.1 h.isCocycle.2 := by
  rw [relEquivAlexanderSpanier_trivialGroupIso, LinearEquiv.symm_apply_eq]
  exact (relEquivTupleCech_relCls hA _ _ h).symm

/-- **Naturality of the comparison** for maps of pairs `f : (X, A) → (Y, B)`. -/
theorem relEquivAlexanderSpanier_naturality (hA : IsClosed A) (hB : IsClosed B) (f : C(X, Y))
    (hAB : A ⊆ f ⁻¹' B) (y : Cech.cohomology PUnit.{1} Y B M n) :
    relEquivAlexanderSpanier M n hA
        ((Cech.cohomologyMap .rel M n f.continuous (fun _ _ => rfl) hAB).hom y) =
      pairAlexanderSpanierMap R f hAB (relEquivAlexanderSpanier M n hB y) := by
  obtain ⟨y, rfl⟩ := (trivialGroupIso B M n).toLinearEquiv.surjective y
  obtain ⟨φ, h⟩ := exists_represents (subset_univ B) y
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (trivialGroupIso_naturality (M := M) f.continuous hAB n)) y
  refine (congrArg (relEquivAlexanderSpanier M n hA) e.symm).trans ?_
  refine ((h.comap f.continuous (subset_univ _) hAB (subset_univ A)).relEquivAlexanderSpanier
    hA).trans ?_
  exact (congrArg (pairAlexanderSpanierMap R f hAB) (h.relEquivAlexanderSpanier hB)).symm

/-- **Naturality of the comparison** for continuous maps. -/
theorem equivAlexanderSpanier_naturality (f : C(X, Y)) (y : Cech.cohomology PUnit.{1} Y ∅ M n) :
    equivAlexanderSpanier M n X ((Cech.cohomologyMap .rel M n f.continuous (fun _ _ => rfl)
        (empty_subset _)).hom y) =
      AlexanderSpanier.map R f (equivAlexanderSpanier M n Y y) :=
  (congrArg (emptyPairEquiv X R M n) (relEquivAlexanderSpanier_naturality isClosed_empty
    isClosed_empty f (empty_subset _) y)).trans (emptyPairEquiv_pairAlexanderSpanierMap R f _ _)

end Theorem

end TopComb.Cech
