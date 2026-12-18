module

public import TopComb.TransformationGroups.ClosedCone
public import TopComb.TransformationGroups.OrbitTypeSets
public import TopComb.TransformationGroups.Classification
public import TopComb.TransformationGroups.Extension
public import TopComb.TransformationGroups.OrthogonalAction

/-!
# Extension of equivariant maps into cones (Lemma II.9.4)

Lemma II.9.4 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 106, proved from the conclusion of Theorem II.9.3, which is stated here as a property of
the `G`-space `Y`.

* `HasTypeExtensionProperty G H n Y`: the conclusion of Theorem II.9.3. For every `G`-space `X`
  (of a fixed universe) all of whose orbits have type `G/H`, with paracompact Hausdorff orbit
  space of dimension `≤ n`, equivariant maps `A → Y` on closed invariant subspaces extend over `X`;
* `IsOrthogonalNeighborhoodRetract G Y`: `Y` embeds in an orthogonal action of `G` on some `ℝᵐ`
  as a neighborhood equivariant retract (p. 106);
* `exists_invariant_extension`, `exists_orthogonal_extension`: the Tietze–Gleason theorem for
  invariant real functions and for maps into an orthogonal representation, with the maps given as
  functions continuous on a closed invariant set;
* `ClosedCone.equivariantMapOfCoord`: an invariant map `f : X → [0, 1]` and a function `θ : X → Y`
  continuous and equivariant on `f⁻¹(0, 1]` give the equivariant map `x ↦ f(x) θ(x)` into `CY`;
* `exists_closedCone_extension`: **Lemma II.9.4**.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Filter TopologicalSpace

namespace TopComb

universe u v w

/-! ### The properties of `Y` in Lemma II.9.4 -/

section Definitions

variable (G : Type v) [Group G] [TopologicalSpace G]

/-- **The extension property of Theorem II.9.3** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem II.9.3 (p. 105)). A `G`-space `Y` has it for a subgroup `H` and
`n : ℕ` when, for every Hausdorff `G`-space `X` (of the universe `u`) all of whose orbits have type
`G/H` and whose orbit space is paracompact and Hausdorff with `dim X/G ≤ n`, every equivariant map
`φ : A → Y` on a closed invariant subspace `A` of `X` extends to an equivariant map `X → Y`. -/
def HasTypeExtensionProperty (H : Subgroup G) (n : ℕ) (Y : Type w) [TopologicalSpace Y]
    [MulAction G Y] : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    [ParacompactSpace (orbitRel.Quotient G X)] [T2Space (orbitRel.Quotient G X)],
    (∀ x : X, orbitTypeOf G x = OrbitType.mk H) → HasCoveringDimLE (orbitRel.Quotient G X) n →
    ∀ A : SubMulAction G X, IsClosed (A : Set X) → ∀ φ : EquivariantMap G A Y,
      ∃ ψ : EquivariantMap G X Y, ∀ a : A, ψ a = φ a

/-- **Neighborhood equivariant retracts in orthogonal actions** (Bredon, *Introduction to Compact
Transformation Groups*, p. 106). `Y` embeds in an orthogonal action of `G` on a euclidean space
as a neighborhood equivariant retract: there are a continuous orthogonal representation
`ρ : G → O(m)`, an equivariant embedding `e : Y → ℝᵐ`, an invariant open set `N ⊇ e(Y)` and a map
`r : N → Y`, equivariant, with `r ∘ e = id`. Then `e ∘ r : N → e(Y)` is an equivariant retraction,
and every equivariant retraction `N → e(Y)` is of this form. -/
def IsOrthogonalNeighborhoodRetract (Y : Type w) [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (e : Y → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin m))) (r : EuclideanSpace ℝ (Fin m) → Y),
    Continuous ρ ∧ IsEmbedding e ∧ (∀ (g : G) (y : Y), e (g • y) = orthogonalOp ρ g (e y)) ∧
      IsOpen N ∧ range e ⊆ N ∧ (∀ g : G, ∀ v ∈ N, orthogonalOp ρ g v ∈ N) ∧
      ContinuousOn r N ∧ (∀ y : Y, r (e y) = y) ∧
      ∀ g : G, ∀ v ∈ N, r (orthogonalOp ρ g v) = g • r v

end Definitions

/-! ### Tietze–Gleason extensions of functions continuous on a closed invariant set -/

section Extension

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormalSpace X]

/-- **Invariant Tietze extension.** For a compact group `G` acting on a normal space `X`, a real
function continuous and invariant on a closed invariant set `A` agrees on `A` with an invariant
map `X → ℝ` (Theorem I.2.3 of Bredon, *Introduction to Compact Transformation Groups*, for the
trivial representation). -/
theorem exists_invariant_extension {A : Set X} (hA : IsClosed A)
    (hAG : ∀ g : G, ∀ a ∈ A, g • a ∈ A) {f : X → ℝ} (hf : ContinuousOn f A)
    (hfG : ∀ g : G, ∀ a ∈ A, f (g • a) = f a) :
    ∃ F : C(X, ℝ), (∀ (g : G) (x : X), F (g • x) = F x) ∧ EqOn F f A := by
  obtain ⟨F₀, hF₀⟩ := ContinuousMap.exists_restrict_eq hA
    ⟨A.domRestrict f, continuousOn_iff_continuous_domRestrict.1 hf⟩
  have hF₀A : ∀ a ∈ A, F₀ a = f a := fun a ha => DFunLike.congr_fun hF₀ ⟨a, ha⟩
  let φ' : C(X, Fin 1 → ℝ) := ⟨fun x _ => F₀ x, by fun_prop⟩
  obtain ⟨ψ, hψ, hψA⟩ := exists_equivariant_extension_of_continuousMap
    (1 : G →* Matrix (Fin 1) (Fin 1) ℝ) continuous_const (A := A) φ' fun g a ha => by
      rw [MonoidHom.one_apply, Matrix.one_mulVec]
      funext i
      change F₀ (g • a) = F₀ a
      rw [hF₀A _ (hAG g a ha), hF₀A a ha, hfG g a ha]
  refine ⟨⟨fun x => ψ x 0, by fun_prop⟩, fun g x => ?_, fun a ha => ?_⟩
  · change ψ (g • x) 0 = ψ x 0
    rw [hψ, MonoidHom.one_apply, Matrix.one_mulVec]
  · change ψ a 0 = f a
    rw [hψA a ha]
    exact hF₀A a ha

/-- **Tietze–Gleason extension into an orthogonal representation** (Theorem I.2.3 of Bredon,
*Introduction to Compact Transformation Groups*). For a compact group `G` acting on a normal
space `X`, a continuous orthogonal representation `ρ : G → O(m)` and a closed invariant set `A`,
a function `f : X → ℝᵐ` continuous on `A` with `f(g a) = ρ(g) f(a)` on `A` agrees on `A` with an
equivariant map `X → ℝᵐ`. -/
theorem exists_orthogonal_extension {m : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)
    (hρ : Continuous ρ) {A : Set X} (hA : IsClosed A) (hAG : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    {f : X → EuclideanSpace ℝ (Fin m)} (hf : ContinuousOn f A)
    (hfG : ∀ g : G, ∀ a ∈ A, f (g • a) = orthogonalOp ρ g (f a)) :
    ∃ F : C(X, EuclideanSpace ℝ (Fin m)),
      (∀ (g : G) (x : X), F (g • x) = orthogonalOp ρ g (F x)) ∧ EqOn F f A := by
  let f' : X → Fin m → ℝ := fun x => WithLp.ofLp (f x)
  have hf' : ContinuousOn f' A := (PiLp.continuous_ofLp 2 _).comp_continuousOn hf
  obtain ⟨F₀, hF₀⟩ := ContinuousMap.exists_restrict_eq hA
    ⟨A.domRestrict f', continuousOn_iff_continuous_domRestrict.1 hf'⟩
  have hF₀A : ∀ a ∈ A, F₀ a = f' a := fun a ha => DFunLike.congr_fun hF₀ ⟨a, ha⟩
  let M : G →* Matrix (Fin m) (Fin m) ℝ := (Matrix.orthogonalGroup (Fin m) ℝ).subtype.comp ρ
  obtain ⟨ψ, hψ, hψA⟩ := exists_equivariant_extension_of_continuousMap M
    (continuous_subtype_val.comp hρ) (A := A) F₀ fun g a ha => by
      rw [hF₀A _ (hAG g a ha), hF₀A a ha]
      change WithLp.ofLp (f (g • a)) = _
      rw [hfG g a ha]
      rfl
  refine ⟨⟨fun x => WithLp.toLp 2 (ψ x), (PiLp.continuous_toLp 2 _).comp ψ.continuous⟩,
    fun g x => ?_, fun a ha => ?_⟩
  · change WithLp.toLp 2 (ψ (g • x)) = orthogonalOp ρ g (WithLp.toLp 2 (ψ x))
    rw [hψ]
    rfl
  · change WithLp.toLp 2 (ψ a) = f a
    rw [hψA a ha, hF₀A a ha]

/-- **Pasting on relatively closed pieces.** A function continuous on `s ∩ V` and on `t ∩ V` for
closed sets `s`, `t` is continuous on `(s ∪ t) ∩ V`. -/
theorem continuousOn_union_inter_of_isClosed {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} {s t V : Set α} (hs : IsClosed s) (ht : IsClosed t)
    (hfs : ContinuousOn f (s ∩ V)) (hft : ContinuousOn f (t ∩ V)) :
    ContinuousOn f ((s ∪ t) ∩ V) := by
  intro x hx
  rw [union_inter_distrib_right]
  have key : ∀ {u : Set α}, IsClosed u → ContinuousOn f (u ∩ V) →
      ContinuousWithinAt f (u ∩ V) x := fun {u} hu hfu => by
    by_cases hxu : x ∈ u
    · exact hfu x ⟨hxu, hx.2⟩
    · exact continuousWithinAt_of_notMem_closure fun h =>
        hxu (closure_minimal inter_subset_left hu h)
  exact (key hs hfs).union (key ht hft)

end Extension

/-! ### Maps into the cone from cone coordinates -/

section ConeMap

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [CompactSpace Y] [MulAction G Y]

/-- **Equivariant maps into the cone from cone coordinates** (Bredon, *Introduction to Compact
Transformation Groups*, p. 107). For compact `Y`, an invariant map `f : X → [0, 1]` and a
function `θ : X → Y`, continuous and equivariant on `f⁻¹(0, 1]`, give the equivariant map
`x ↦ f(x) θ(x)` into the cone `CY`. -/
def ClosedCone.equivariantMapOfCoord (f : C(X, unitInterval))
    (hf : ∀ (g : G) (x : X), f (g • x) = f x) (θ : X → Y) (hθ : ContinuousOn θ {x | f x ≠ 0})
    (hθG : ∀ (g : G) (x : X), f x ≠ 0 → θ (g • x) = g • θ x) :
    EquivariantMap G X (ClosedCone Y) where
  toFun x := ClosedCone.mk (f x) (θ x)
  continuous_toFun := ClosedCone.continuous_mk_comp f.continuous hθ
  map_smul' g x := by
    change ClosedCone.mk (f (g • x)) (θ (g • x)) = g • ClosedCone.mk (f x) (θ x)
    rw [ClosedCone.smul_mk, hf]
    by_cases hx : f x = 0
    · rw [hx]
      exact ClosedCone.mk_zero _ _
    · rw [hθG g x hx]

theorem ClosedCone.equivariantMapOfCoord_apply (f : C(X, unitInterval))
    (hf : ∀ (g : G) (x : X), f (g • x) = f x) (θ : X → Y) (hθ : ContinuousOn θ {x | f x ≠ 0})
    (hθG : ∀ (g : G) (x : X), f x ≠ 0 → θ (g • x) = g • θ x) (x : X) :
    ClosedCone.equivariantMapOfCoord f hf θ hθ hθG x = ClosedCone.mk (f x) (θ x) :=
  rfl

end ConeMap

/-! ### Lemma II.9.4 -/

section Lemma94

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- An invariant map to `ℝ` vanishing exactly on a closed invariant set `C`, for a `G`-space with
metrizable orbit space: the distance from `C/G` in a metric on `X/G`. -/
theorem exists_invariant_eq_zero_iff {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [MetrizableSpace (orbitRel.Quotient G X)] {C : Set X}
    (hC : IsClosed C) (hCG : ∀ g : G, ∀ x ∈ C, g • x ∈ C) :
    ∃ d : C(X, ℝ), (∀ (g : G) (x : X), d (g • x) = d x) ∧ (∀ x ∈ C, d x = 0) ∧
      ∀ x ∉ C, 0 < d x := by
  by_cases hne : C.Nonempty
  · let _ := metrizableSpaceMetric (orbitRel.Quotient G X)
    let Q := Quotient.mk (orbitRel G X) '' C
    have hQ : IsClosed Q := isClosedMap_orbitRel_mk _ hC
    refine ⟨⟨fun x => Metric.infDist (Quotient.mk (orbitRel G X) x) Q,
      (Metric.continuous_infDist_pt Q).comp continuous_quot_mk⟩, fun g x => ?_,
      fun x hx => Metric.infDist_zero_of_mem (mem_image_of_mem _ hx), fun x hx => ?_⟩
    · change Metric.infDist _ Q = Metric.infDist _ Q
      rw [quotient_mk_orbitRel_smul]
    · refine (hQ.notMem_iff_infDist_pos (hne.image _)).1 fun ⟨y, hy, hyx⟩ => hx ?_
      obtain ⟨g, rfl⟩ := orbitRel_apply.1 (Quotient.exact hyx)
      simpa using hCG g⁻¹ _ hy
  · refine ⟨ContinuousMap.const X 1, fun _ _ => rfl, fun x hx => (hne ⟨x, hx⟩).elim,
      fun _ _ => one_pos⟩

/-- **The last step of the proof of Lemma II.9.4** (Bredon, *Introduction to Compact
Transformation Groups*, pp. 107–108). Let `Y` be a neighborhood equivariant retract in an
orthogonal action, `X` a Hausdorff `G`-space with metrizable orbit space, `C ⊆ X` closed and
invariant, `f : X → [0, 1]` invariant and `θ : X → Y` continuous and equivariant on
`C ∩ f⁻¹(0, 1]`. Then there are an invariant `f' : X → [0, 1]` equal to `f` on `C` and a function
`θ' : X → Y`, continuous and equivariant on `f'⁻¹(0, 1]`, equal to `θ` on `C ∩ f⁻¹(0, 1]`: `θ`
extends by Tietze–Gleason into `ℝᵐ` and the retraction to a neighborhood `W` of `C ∩ f⁻¹(0, 1]`,
and `f`, extended by `0` off `W`, extends by Tietze. -/
theorem exists_coord_extension_of_retract {Y : Type w} [TopologicalSpace Y] [MulAction G Y]
    (hYr : IsOrthogonalNeighborhoodRetract G Y) {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [MetrizableSpace (orbitRel.Quotient G X)] {C : Set X}
    (hC : IsClosed C) (hCG : ∀ g : G, ∀ x ∈ C, g • x ∈ C) (f : C(X, unitInterval))
    (hf : ∀ (g : G) (x : X), f (g • x) = f x) {θ : X → Y}
    (hθ : ContinuousOn θ (C ∩ {x | f x ≠ 0}))
    (hθG : ∀ g : G, ∀ x ∈ C, f x ≠ 0 → θ (g • x) = g • θ x) :
    ∃ (f' : C(X, unitInterval)) (θ' : X → Y), (∀ (g : G) (x : X), f' (g • x) = f' x) ∧
      ContinuousOn θ' {x | f' x ≠ 0} ∧ (∀ (g : G) (x : X), f' x ≠ 0 → θ' (g • x) = g • θ' x) ∧
      EqOn f' f C ∧ EqOn θ' θ (C ∩ {x | f x ≠ 0}) := by
  classical
  obtain ⟨m, ρ, e, N, r, hρ, he, heG, hN, heN, hNG, hr, hre, hrG⟩ := hYr
  have : ParacompactSpace X := paracompactSpace_of_orbitRel_quotient (G := G)
  let U : Set X := {x | f x ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage f.continuous
  have hUG : ∀ (g : G) (x : X), g • x ∈ U ↔ x ∈ U := fun g x => by
    change f (g • x) ≠ 0 ↔ f x ≠ 0
    rw [hf]
  let US : SubMulAction G X := ⟨U, fun g x hx => (hUG g x).2 hx⟩
  have : NormalSpace US := normalSpace_subtype US
  -- Tietze–Gleason on `U` for `e ∘ θ` on the closed set `C ∩ U`.
  obtain ⟨Φ, hΦ, hΦC⟩ := exists_orthogonal_extension (X := US) ρ hρ
    (A := Subtype.val ⁻¹' C) (hC.preimage continuous_subtype_val)
    (fun g x hx => hCG g (x : X) hx) (f := fun x => e (θ (x : X)))
    (he.continuous.comp_continuousOn (hθ.comp continuous_subtype_val.continuousOn
      fun x hx => ⟨hx, x.2⟩))
    (fun g x hx => by
      change e (θ (g • (x : X))) = _
      rw [hθG g x hx x.2, heG])
  let Φ' : X → EuclideanSpace ℝ (Fin m) := fun x => if hx : x ∈ U then Φ ⟨x, hx⟩ else 0
  have hΦ'U : ∀ x (hx : x ∈ U), Φ' x = Φ ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have hΦ'c : ContinuousOn Φ' U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict Φ' = Φ := funext fun x => hΦ'U x x.2
    rw [this]
    exact Φ.continuous
  have hΦ'G : ∀ (g : G) (x : X), x ∈ U → Φ' (g • x) = orthogonalOp ρ g (Φ' x) := fun g x hx => by
    rw [hΦ'U x hx, hΦ'U _ ((hUG g x).2 hx)]
    exact hΦ g ⟨x, hx⟩
  let W : Set X := U ∩ Φ' ⁻¹' N
  have hW : IsOpen W := hΦ'c.isOpen_inter_preimage hU hN
  have hWG : ∀ (g : G) (x : X), x ∈ W → g • x ∈ W := fun g x hx =>
    ⟨(hUG g x).2 hx.1, by
      change Φ' (g • x) ∈ N
      rw [hΦ'G g x hx.1]
      exact hNG g _ hx.2⟩
  have hWG' : ∀ (g : G) (x : X), g • x ∈ W ↔ x ∈ W := fun g x =>
    ⟨fun h => by simpa using hWG g⁻¹ _ h, hWG g x⟩
  have hCW : ∀ x ∈ C, x ∈ U → x ∈ W ∧ Φ' x = e (θ x) := fun x hxC hxU => by
    have h : Φ' x = e (θ x) := (hΦ'U x hxU).trans (hΦC (show (⟨x, hxU⟩ : US) ∈
      Subtype.val ⁻¹' C from hxC))
    exact ⟨⟨hxU, by change Φ' x ∈ N; rw [h]; exact heN (mem_range_self _)⟩, h⟩
  let θ' : X → Y := fun x => r (Φ' x)
  have hθ'c : ContinuousOn θ' W := hr.comp (hΦ'c.mono inter_subset_left) fun x hx => hx.2
  -- The coordinate: `f` on `C`, `0` off `W`, extended invariantly.
  let f₃ : X → ℝ := fun x => if x ∈ W then (f x : ℝ) else 0
  have hf₃C : EqOn f₃ (fun x => (f x : ℝ)) C := fun x hxC => by
    by_cases hxW : x ∈ W
    · exact ite_eq_left hxW
    · have hx0 : f x = 0 := by
        by_contra h
        exact hxW (hCW x hxC h).1
      change (if x ∈ W then (f x : ℝ) else 0) = f x
      rw [ite_eq_right hxW, hx0]
      rfl
  have hf₃c : ContinuousOn f₃ (C ∪ Wᶜ) :=
    ContinuousOn.union_of_isClosed
      ((continuous_subtype_val.comp f.continuous).continuousOn.congr hf₃C)
      (continuousOn_const.congr fun x hx => ite_eq_right hx) hC hW.isClosed_compl
  have hf₃G : ∀ g : G, ∀ x ∈ C ∪ Wᶜ, f₃ (g • x) = f₃ x := fun g x _ => by
    by_cases hxW : x ∈ W
    · simp only [f₃, hxW, hWG g x hxW, ↓reduceIte, hf]
    · have : g • x ∉ W := fun h => hxW ((hWG' g x).1 h)
      simp only [f₃, hxW, this, ↓reduceIte]
  obtain ⟨E, hEG, hEC⟩ := exists_invariant_extension (hC.union hW.isClosed_compl)
    (fun g x hx => hx.imp (hCG g x) fun h h' => h ((hWG' g x).1 h')) hf₃c hf₃G
  let f' : C(X, unitInterval) := ⟨fun x => Set.projIcc 0 1 zero_le_one (E x), by fun_prop⟩
  have hf'C : EqOn f' f C := fun x hxC => by
    change Set.projIcc 0 1 zero_le_one (E x) = f x
    rw [hEC (Or.inl hxC), hf₃C hxC]
    exact Set.projIcc_val zero_le_one (f x)
  have hf'W : ∀ x, f' x ≠ 0 → x ∈ W := fun x hx => by
    by_contra hxW
    apply hx
    change Set.projIcc 0 1 zero_le_one (E x) = 0
    rw [hEC (Or.inr hxW)]
    change Set.projIcc 0 1 zero_le_one (if x ∈ W then (f x : ℝ) else 0) = 0
    rw [ite_eq_right hxW]
    exact Set.projIcc_left zero_le_one
  refine ⟨f', θ', fun g x => ?_, hθ'c.mono hf'W, fun g x hx => ?_, hf'C, fun x hx => ?_⟩
  · change Set.projIcc 0 1 zero_le_one (E (g • x)) = Set.projIcc 0 1 zero_le_one (E x)
    rw [hEG]
  · have hxW := hf'W x hx
    change r (Φ' (g • x)) = g • r (Φ' x)
    rw [hΦ'G g x hxW.1]
    exact hrG g _ hxW.2
  · change r (Φ' x) = θ x
    rw [(hCW x hx.1 hx.2).2, hre]

/-- **Lemma II.9.4** (Bredon, *Introduction to Compact Transformation Groups*, Lemma II.9.4
(p. 106)). Let `G` be a compact Lie group, `H` a closed subgroup and `Y` a nonempty compact
Hausdorff `G`-space all of whose orbits have type `G/H`, with the extension property of
Theorem II.9.3 for `H` and `n`, embedded in an orthogonal `G`-action as a neighborhood equivariant
retract. Let `X` be a Hausdorff `G`-space with `X/G` metrizable and `dim X/G ≤ n`, `A ⊆ X` closed
and invariant, and `φ : A → CY` equivariant with `φ⁻¹(0) ∩ X_(H) = ∅`. Then `φ` extends to an
equivariant map `ψ : X → CY` with `ψ⁻¹(0) ∩ X_(H) = ∅`. -/
theorem exists_closedCone_extension (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) {n : ℕ} {Y : Type w} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [Nonempty Y] [MulAction G Y] [ContinuousSMul G Y]
    (hYH : ∀ y : Y, orbitTypeOf G y = OrbitType.mk H)
    (hYext : HasTypeExtensionProperty.{u} G H n Y) (hYr : IsOrthogonalNeighborhoodRetract G Y)
    {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    [MetrizableSpace (orbitRel.Quotient G X)] (hX : HasCoveringDimLE (orbitRel.Quotient G X) n)
    (A : SubMulAction G X) (hA : IsClosed (A : Set X)) (φ : EquivariantMap G A (ClosedCone Y))
    (hφ : ∀ a : A, (a : X) ∈ pointsOfType G H → ClosedCone.coord (φ a) ≠ 0) :
    ∃ ψ : EquivariantMap G X (ClosedCone Y), (∀ a : A, ψ a = φ a) ∧
      ∀ x ∈ pointsOfType G H, ClosedCone.coord (ψ x) ≠ 0 := by
  classical
  have : ParacompactSpace X := paracompactSpace_of_orbitRel_quotient (G := G)
  have : CompletelyRegularSpace X := inferInstance
  -- Cone coordinates of `φ`: `φ(a) = f(a) θ(a)`.
  let F : X → unitInterval := fun x => if h : x ∈ A then ClosedCone.coord (φ ⟨x, h⟩) else 0
  let Θ : X → Y := fun x =>
    if h : x ∈ A then ClosedCone.base (φ ⟨x, h⟩) else Classical.arbitrary Y
  have hFA : ∀ a : A, F a = ClosedCone.coord (φ a) := fun a => dite_eq_left a.2
  have hΘA : ∀ a : A, Θ a = ClosedCone.base (φ a) := fun a => dite_eq_left a.2
  have hφFΘ : ∀ a : A, φ a = ClosedCone.mk (F a) (Θ a) := fun a => by
    rw [hFA, hΘA, ClosedCone.mk_coord_base]
  have hFc : ContinuousOn F A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (A : Set X).domRestrict F = fun a => ClosedCone.coord (φ a) := funext hFA
    rw [this]
    exact ClosedCone.continuous_coord.comp φ.continuous
  have hΘc : ContinuousOn Θ ((A : Set X) ∩ {x | F x ≠ 0}) := by
    rintro x ⟨hxA, hx⟩
    refine ContinuousWithinAt.mono ?_ inter_subset_left
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ hxA]
    have : (A : Set X).domRestrict Θ = fun a => ClosedCone.base (φ a) := funext hΘA
    rw [this]
    have hc : ClosedCone.coord (φ ⟨x, hxA⟩) ≠ 0 := by rwa [← hFA ⟨x, hxA⟩]
    exact (ClosedCone.continuousOn_base.continuousAt
      (ClosedCone.isOpen_setOf_coord_ne_zero.mem_nhds hc)).comp φ.continuous.continuousAt
  have hFG : ∀ (g : G), ∀ x ∈ A, F (g • x) = F x := fun g x hx => by
    rw [hFA ⟨g • x, A.smul_mem g hx⟩, hFA ⟨x, hx⟩]
    change ClosedCone.coord (φ (g • ⟨x, hx⟩)) = _
    rw [φ.map_smul, ClosedCone.coord_smul]
  have hΘG : ∀ (g : G), ∀ x ∈ A, F x ≠ 0 → Θ (g • x) = g • Θ x := fun g x hx hFx => by
    rw [hΘA ⟨g • x, A.smul_mem g hx⟩, hΘA ⟨x, hx⟩]
    change ClosedCone.base (φ (g • ⟨x, hx⟩)) = _
    rw [φ.map_smul, ClosedCone.base_smul]
    rwa [← hFA ⟨x, hx⟩]
  -- Off the vertex the orbit type of `x` is at least the type `G/H` of `Y`.
  have hle : ∀ x ∈ A, F x ≠ 0 → orbitTypeOf G x ≤ OrbitType.mk H := fun x hx hFx => by
    have h1 : stabilizer G x ≤ stabilizer G (φ ⟨x, hx⟩) := by
      rw [← SubMulAction.stabilizer_of_subMul (⟨x, hx⟩ : A)]
      exact stabilizer_le_stabilizer_apply φ.map_smul _
    have hc : ClosedCone.coord (φ ⟨x, hx⟩) ≠ 0 := by rwa [← hFA ⟨x, hx⟩]
    rw [ClosedCone.stabilizer_eq_stabilizer_base hc] at h1
    rw [← hYH (ClosedCone.base (φ ⟨x, hx⟩))]
    exact orbitType_mk_mono h1
  have hPA : ∀ x ∈ A, x ∈ pointsOfType G H → F x ≠ 0 := fun x hxA hxP => by
    rw [hFA ⟨x, hxA⟩]
    exact hφ ⟨x, hxA⟩ hxP
  -- The sets of points of type `< G/H`, `≤ G/H` and `= G/H`.
  let L : Set X := pointsOfTypeLT G H
  let B : Set X := pointsOfTypeLE G H
  let P : Set X := pointsOfType G H
  have hLc : IsClosed L := isClosed_pointsOfTypeLT hG
  have hBc : IsClosed B := isClosed_pointsOfTypeLE
  have hPB : P = B \ L := pointsOfType_eq_diff hH
  have hAL : ∀ x ∈ A, x ∈ L → F x = 0 := fun x hxA hxL => by
    by_contra h
    exact lt_irrefl _ (lt_of_lt_of_le hxL (hle x hxA h))
  have hLG : ∀ (g : G), ∀ x ∈ L, g • x ∈ L := fun g x hx => smul_mem_pointsOfTypeLT g hx
  have hBG : ∀ (g : G), ∀ x ∈ B, g • x ∈ B := fun g x hx => smul_mem_pointsOfTypeLE g hx
  have hAG' : ∀ (g : G) (x : X), g • x ∈ A ↔ x ∈ A := fun g x =>
    ⟨fun h => by simpa using A.smul_mem g⁻¹ h, fun h => A.smul_mem g h⟩
  -- Extend `f` by `0` to the orbits of type `< G/H`, then to `X`, positive off `A ∪ L`.
  let F₁ : X → ℝ := fun x => if x ∈ A then (F x : ℝ) else 0
  have hF₁c : ContinuousOn F₁ ((A : Set X) ∪ L) :=
    ContinuousOn.union_of_isClosed
      ((continuous_subtype_val.comp_continuousOn hFc).congr fun x hx => ite_eq_left hx)
      ((continuousOn_const (c := (0 : ℝ))).congr fun x hx => by
        by_cases hxA : x ∈ A
        · simp only [F₁, hxA, ↓reduceIte, hAL x hxA hx, Set.Icc.coe_zero]
        · simp only [F₁, hxA, ↓reduceIte])
      hA hLc
  have hF₁G : ∀ (g : G), ∀ x ∈ (A : Set X) ∪ L, F₁ (g • x) = F₁ x := fun g x _ => by
    by_cases hxA : x ∈ A
    · simp only [F₁, hxA, A.smul_mem g hxA, ↓reduceIte, hFG g x hxA]
    · have : g • x ∉ A := fun h => hxA ((hAG' g x).1 h)
      simp only [F₁, hxA, this, ↓reduceIte]
  have hALG : ∀ (g : G), ∀ x ∈ (A : Set X) ∪ L, g • x ∈ (A : Set X) ∪ L := fun g x hx =>
    hx.imp (A.smul_mem g) (hLG g x)
  obtain ⟨E₁, hE₁G, hE₁⟩ := exists_invariant_extension (hA.union hLc) hALG hF₁c hF₁G
  obtain ⟨d, hdG, hd0, hdpos⟩ := exists_invariant_eq_zero_iff (G := G) (hA.union hLc) hALG
  let F₂ : C(X, unitInterval) :=
    ⟨fun x => Set.projIcc 0 1 zero_le_one (max (E₁ x) 0 + d x), by fun_prop⟩
  have hF₂G : ∀ (g : G) (x : X), F₂ (g • x) = F₂ x := fun g x => by
    change Set.projIcc 0 1 zero_le_one (max (E₁ (g • x)) 0 + d (g • x)) = _
    rw [hE₁G, hdG]
    rfl
  have hF₁I : ∀ x, F₁ x ∈ Icc (0 : ℝ) 1 := fun x => by
    by_cases hxA : x ∈ A
    · simp only [F₁, hxA, ↓reduceIte]
      exact (F x).2
    · simp only [F₁, hxA, ↓reduceIte]
      exact ⟨le_rfl, zero_le_one⟩
  have hF₂AL : ∀ x ∈ (A : Set X) ∪ L, (F₂ x : ℝ) = F₁ x := fun x hx => by
    change ((Set.projIcc 0 1 zero_le_one (max (E₁ x) 0 + d x) : Icc (0 : ℝ) 1) : ℝ) = F₁ x
    rw [hE₁ hx, hd0 x hx, add_zero, max_eq_left (hF₁I x).1, Set.projIcc_of_mem _ (hF₁I x)]
  have hF₂pos : ∀ x ∉ (A : Set X) ∪ L, F₂ x ≠ 0 := fun x hx h => by
    have h' : ((Set.projIcc 0 1 zero_le_one (max (E₁ x) 0 + d x) : Icc (0 : ℝ) 1) : ℝ) = 0 :=
      congrArg Subtype.val h
    rw [Set.coe_projIcc] at h'
    have := hdpos x hx
    have : 0 < max (E₁ x) 0 + d x := by positivity
    rcases max_cases (0 : ℝ) (min 1 (max (E₁ x) 0 + d x)) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · rw [h1] at h'
      rcases min_cases (1 : ℝ) (max (E₁ x) 0 + d x) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
    · rw [h1] at h'
      rcases min_cases (1 : ℝ) (max (E₁ x) 0 + d x) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
  have hF₂F : ∀ x ∈ A, F₂ x = F x := fun x hx =>
    Subtype.ext ((hF₂AL x (Or.inl hx)).trans (ite_eq_left hx))
  have hF₂L : ∀ x ∈ L, F₂ x = 0 := fun x hx => by
    refine Subtype.ext ((hF₂AL x (Or.inr hx)).trans ?_)
    by_cases hxA : x ∈ A
    · simp only [F₁, hxA, ↓reduceIte, hAL x hxA hx, Set.Icc.coe_zero]
    · simp only [F₁, hxA, ↓reduceIte, Set.Icc.coe_zero]
  -- Theorem II.9.3 on `X_(H)` extends `θ` from `A ∩ X_(H)`.
  let PS : SubMulAction G X := ⟨P, fun g x hx => smul_mem_pointsOfType g hx⟩
  have : MetrizableSpace (orbitRel.Quotient G PS) := metrizableSpace_orbitRel_quotient_subtype PS
  have hPS : ∀ s : PS, orbitTypeOf G s = OrbitType.mk H := fun s => by
    change OrbitType.mk (stabilizer G s) = _
    rw [SubMulAction.stabilizer_of_subMul]
    exact s.2
  let AS : SubMulAction G PS := ⟨{s | (s : X) ∈ A}, fun g s hs => A.smul_mem g hs⟩
  have hAS : IsClosed (AS : Set PS) := hA.preimage continuous_subtype_val
  let φS : EquivariantMap G AS Y :=
    { toFun := fun s => Θ ((s : PS) : X)
      continuous_toFun := hΘc.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun s => ⟨s.2, hPA _ s.2 s.1.2⟩
      map_smul' := fun g s => hΘG g _ s.2 (hPA _ s.2 s.1.2) }
  obtain ⟨ψS, hψS⟩ := hYext PS hPS (hasCoveringDimLE_orbitRel_quotient_subtype PS hX) AS hAS φS
  let Θ₂ : X → Y := fun x => if hx : x ∈ P then ψS ⟨x, hx⟩ else Θ x
  have hΘ₂P : ∀ x (hx : x ∈ P), Θ₂ x = ψS ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have hΘ₂Θ : ∀ x ∈ A, F x ≠ 0 → Θ₂ x = Θ x := fun x hxA _ => by
    by_cases hxP : x ∈ P
    · rw [hΘ₂P x hxP]
      exact hψS ⟨⟨x, hxP⟩, hxA⟩
    · exact dite_eq_right hxP
  let C : Set X := (A : Set X) ∪ B
  have hCc : IsClosed C := hA.union hBc
  have hCG : ∀ (g : G), ∀ x ∈ C, g • x ∈ C := fun g x hx => hx.imp (A.smul_mem g) (hBG g x)
  have hBP : ∀ x ∈ B, F₂ x ≠ 0 → x ∈ P := fun x hxB hx => by
    rw [hPB]
    exact ⟨hxB, fun hxL => hx (hF₂L x hxL)⟩
  have hCcase : ∀ x ∈ C, F₂ x ≠ 0 → (x ∈ A ∧ F x ≠ 0) ∨ x ∈ P := fun x hx hF => by
    rcases hx with hxA | hxB
    · exact Or.inl ⟨hxA, by rwa [← hF₂F x hxA]⟩
    · exact Or.inr (hBP x hxB hF)
  have hΘ₂c : ContinuousOn Θ₂ (C ∩ {x | F₂ x ≠ 0}) := by
    refine continuousOn_union_inter_of_isClosed hA hBc ?_ ?_
    · have hsub : ∀ x ∈ (A : Set X) ∩ {x | F₂ x ≠ 0}, x ∈ (A : Set X) ∩ {x | F x ≠ 0} :=
        fun x hx => ⟨hx.1, by
          have h := hx.2
          change F₂ x ≠ 0 at h
          rwa [hF₂F x hx.1] at h⟩
      exact (hΘc.mono hsub).congr fun x hx => hΘ₂Θ x hx.1 (hsub x hx).2
    · have hPc : ContinuousOn Θ₂ P := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : P.domRestrict Θ₂ = ψS := funext fun x => hΘ₂P x x.2
        rw [this]
        exact ψS.continuous
      exact hPc.mono fun x hx => hBP x hx.1 hx.2
  have hΘ₂G : ∀ (g : G), ∀ x ∈ C, F₂ x ≠ 0 → Θ₂ (g • x) = g • Θ₂ x := fun g x hx hF => by
    by_cases hxP : x ∈ P
    · rw [hΘ₂P x hxP, hΘ₂P _ (smul_mem_pointsOfType g hxP)]
      exact ψS.map_smul g ⟨x, hxP⟩
    · obtain ⟨hxA, hFx⟩ := (hCcase x hx hF).resolve_right hxP
      have hgP : g • x ∉ P := fun h => hxP (by simpa using smul_mem_pointsOfType g⁻¹ h)
      have e1 : Θ₂ (g • x) = Θ (g • x) := dite_eq_right hgP
      have e2 : Θ₂ x = Θ x := dite_eq_right hxP
      rw [e1, e2]
      exact hΘG g x hxA hFx
  -- The last step: Tietze–Gleason, the retraction and Tietze on the coordinate.
  obtain ⟨f', θ', hf'G, hθ'c, hθ'G, hf'C, hθ'C⟩ :=
    exists_coord_extension_of_retract hYr hCc hCG F₂ hF₂G hΘ₂c hΘ₂G
  refine ⟨ClosedCone.equivariantMapOfCoord f' hf'G θ' hθ'c hθ'G, fun a => ?_, fun x hxP => ?_⟩
  · rw [ClosedCone.equivariantMapOfCoord_apply, hφFΘ a]
    have hf'a : f' a = F a := (hf'C (Or.inl a.2)).trans (hF₂F a a.2)
    rw [hf'a]
    by_cases ha : F a = 0
    · rw [ha]
      exact ClosedCone.mk_zero _ _
    · have h2 : F₂ a ≠ 0 := by rwa [hF₂F a a.2]
      rw [hθ'C ⟨Or.inl a.2, h2⟩, hΘ₂Θ a a.2 ha]
  · rw [ClosedCone.equivariantMapOfCoord_apply, ClosedCone.coord_mk,
      hf'C (Or.inr (pointsOfType_subset_pointsOfTypeLE hxP))]
    by_cases hxA : x ∈ A
    · rw [hF₂F x hxA]
      exact hPA x hxA hxP
    · refine hF₂pos x fun h => h.elim hxA fun hxL => ?_
      exact Set.disjoint_iff.1 disjoint_pointsOfType_pointsOfTypeLT ⟨hxP, hxL⟩

end Lemma94

end TopComb
