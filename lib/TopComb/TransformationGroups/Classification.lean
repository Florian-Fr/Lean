module

public import TopComb.TransformationGroups.CoveringHomotopy
public import TopComb.TransformationGroups.ParacompactOrbit
public import PaperLib.Topology.Dimension.LocalDimension

/-!
# Universal `G`-spaces and classifying orbit spaces

Definition II.9.6 and Theorem II.9.7 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972). Dimension is the Lebesgue covering dimension `HasCoveringDimLE`
of the vendored PaperLib (`dim X ≤ n`); `dim W ≤ n - 1` is `HasCoveringDimLT W n`.

* `HasOrbitTypesIn G S X`: the `G`-space `X` has type `S`, that is, every orbit type occurring in
  `X` belongs to the set `S` of orbit types (p. 105).
* `IsNUniversal G n S Y`: `Y` is `n`-universal for `G`-structures of type `S` (Definition II.9.6),
  the conclusion of Theorem II.9.5: `Y` has type `S`, and for every metrizable `G`-space `X` of
  type `S` with `dim X/G ≤ n`, every orbit structure preserving equivariant map from a closed
  invariant subspace of `X` to `Y` extends to an orbit structure preserving equivariant map
  `X → Y`. The spaces `X` range over a fixed universe `u`.
* `IsNUniversal.exists_equivariantHomeomorph_pullback`: every metrizable `G`-space `X` of type
  `S` with `dim X/G ≤ n` is equivalent over `X/G` to a pull-back `f*Y` along an orbit structure
  preserving map `f : X/G → Y/G` (Theorem II.9.7(i)).
* `IsNUniversal.exists_homotopy_of_equivariantHomeomorph`: for metrizable `W` with
  `dim W ≤ n - 1` and metrizable `Y`, maps `f₀, f₁ : W → Y/G` with `f₀*Y ≈ f₁*Y` over `W` are
  homotopic through maps preserving the orbit structure (Theorem II.9.7(ii), "only if").
  Universality is applied to the pull-back of `Y` along `W × I → W → Y/G`, a model of the
  mapping cylinder of the equivalence, with the two ends as the closed invariant subspace.
* `IsNUniversal.exists_equivariantHomeomorph_pullback_iff`: Theorem II.9.7(ii), both directions;
  "if" is Theorem II.7.4.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace

universe u v w

namespace TopComb

section Definitions

variable (G : Type*) [Group G]

/-- **`G`-spaces of type `S`.** A `G`-space `X` has type `S`, for a set `S` of orbit types, when
every orbit type occurring in `X` is in `S` (Bredon, *Introduction to Compact Transformation
Groups*, Section II.9 (p. 105)). -/
def HasOrbitTypesIn (S : Set (OrbitType G)) (X : Type*) [MulAction G X] : Prop :=
  ∀ x : X, orbitTypeOf G x ∈ S

variable [TopologicalSpace G]

/-- **`n`-universal `G`-spaces** (Bredon, *Introduction to Compact Transformation Groups*,
Definition II.9.6 (p. 110)). A `G`-space `Y` of type `S` is `n`-universal for `G`-structures of
type `S` when it satisfies the conclusion of Theorem II.9.5: for every metrizable `G`-space `X`
(of the universe `u`) of type `S` with `dim X/G ≤ n`, every orbit structure preserving
equivariant map `φ : A → Y` on a closed invariant subspace `A` of `X` extends to an orbit
structure preserving equivariant map `ψ : X → Y`. -/
def IsNUniversal (n : ℕ) (S : Set (OrbitType G)) (Y : Type*) [TopologicalSpace Y]
    [MulAction G Y] : Prop :=
  HasOrbitTypesIn G S Y ∧
    ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X],
      HasOrbitTypesIn G S X → HasCoveringDimLE (orbitRel.Quotient G X) n →
      ∀ A : SubMulAction G X, IsClosed (A : Set X) → ∀ φ : EquivariantMap G A Y,
        PreservesOrbitStructure G (orbitStructure G) (orbitStructure G)
          (orbitSpaceMap φ φ.map_smul) →
        ∃ ψ : EquivariantMap G X Y,
          PreservesOrbitStructure G (orbitStructure G) (orbitStructure G)
            (orbitSpaceMap ψ ψ.map_smul) ∧ ∀ a : A, ψ a = φ a

end Definitions

/-- An injective equivariant map keeps isotropy groups. -/
theorem stabilizer_apply_eq_of_injective {G X Y : Type*} [Group G] [MulAction G X]
    [MulAction G Y] {f : X → Y} (hinj : Function.Injective f)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (x : X) :
    stabilizer G (f x) = stabilizer G x := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hf]
  exact ⟨fun h => hinj h, fun h => by rw [h]⟩

/-- For metrizable `W` with `dim W ≤ n - 1`, `dim (W × I) ≤ n` (the PaperLib bound
`dim (W × [a, b]) ≤ dim W + 1` for paracompact spaces). -/
theorem hasCoveringDimLE_prod_unitInterval {W : Type*} [TopologicalSpace W] [MetrizableSpace W]
    {n : ℕ} (hW : HasCoveringDimLT W n) : HasCoveringDimLE (W × unitInterval) n := by
  cases n with
  | zero =>
    have : IsEmpty W := hasCoveringDimLT_zero_iff.1 hW
    exact hasCoveringDimLT_of_isEmpty _ _
  | succ m =>
    let _ := metrizableSpaceMetric W
    exact HasCoveringDimLE.prod_Icc_of_paracompact (X := W) hW 0 1

section Universal

variable {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ} {S : Set (OrbitType G)}
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y]

/-- An `n`-universal `G`-space of type `S` has type `S`. -/
theorem IsNUniversal.hasOrbitTypesIn (hY : IsNUniversal.{u} G n S Y) : HasOrbitTypesIn G S Y :=
  hY.1

/-- **Theorem II.9.7(i).** Let `G` be compact and `Y` an `n`-universal `G`-space of type `S`. A
metrizable `G`-space `X` of type `S` with `dim X/G ≤ n` is equivalent over `X/G` to the pull-back
`f*Y` along an orbit structure preserving map `f : X/G → Y/G`: universality for `A = ∅` gives an
orbit structure preserving equivariant map `X → Y`, and the induced map `X → f*Y` is an
equivalence (Exercise I.10). -/
theorem IsNUniversal.exists_equivariantHomeomorph_pullback [IsTopologicalGroup G]
    [CompactSpace G] [ContinuousSMul G Y] [T2Space Y] (hY : IsNUniversal.{u} G n S Y)
    (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
    (hX : HasOrbitTypesIn G S X) (hdim : HasCoveringDimLE (orbitRel.Quotient G X) n) :
    ∃ f : C(orbitRel.Quotient G X, orbitRel.Quotient G Y),
      PreservesOrbitStructure G (orbitStructure G) (orbitStructure G) f ∧
      ∃ Θ : EquivariantHomeomorph G X (Pullback f),
        ∀ x, Pullback.fst f (Θ x) = Quotient.mk (orbitRel G X) x := by
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  have : IsEmpty (⊥ : SubMulAction G X) := ⟨fun a => notMem_empty (a : X) a.2⟩
  obtain ⟨ψ, hψ, -⟩ := hY.2 X hX hdim ⊥ isClosed_empty (EquivariantMap.ofIsEmpty G _ Y)
    fun q => Quotient.inductionOn q fun a => isEmptyElim a
  let f : C(orbitRel.Quotient G X, orbitRel.Quotient G Y) :=
    ⟨orbitSpaceMap ψ ψ.map_smul, continuous_orbitSpaceMap ψ.continuous ψ.map_smul⟩
  obtain ⟨Θ, hΘ⟩ := Pullback.exists_equivariantHomeomorph_lift (h := f) (Homeomorph.refl _) ψ
    (fun _ => rfl) fun x => (stabilizer_eq_of_orbitTypeOf_eq ψ.map_smul
      ((preservesOrbitStructure_orbitSpaceMap_iff _ _).1 hψ x)).le
  exact ⟨f, hψ, Θ, fun x => (hΘ x).1⟩

/-- **Theorem II.9.7(ii), "only if".** Let `G` be compact, `Y` a metrizable `n`-universal
`G`-space of type `S` (for spaces of the universe `max v w`), and `W` a metrizable space with
`dim W ≤ n - 1`. If the pull-backs `f₀*Y` and `f₁*Y` along `f₀, f₁ : W → Y/G` are equivalent over
`W`, then `f₀` and `f₁` are homotopic through maps preserving the orbit structure. Universality is
applied to the pull-back `X` of `Y` along `W × I → W → Y/G` (the mapping cylinder of the
equivalence, with `X/G ≈ W × I` of dimension `≤ n`) and to the map on the ends `t = 0` and
`t = 1` given by `f₀*Y → Y` and `f₀*Y ≈ f₁*Y → Y`. -/
theorem IsNUniversal.exists_homotopy_of_equivariantHomeomorph [ContinuousSMul G Y]
    [MetrizableSpace Y] (hY : IsNUniversal.{max v w} G n S Y) {W : Type v} [TopologicalSpace W]
    [MetrizableSpace W] (hW : HasCoveringDimLT W n) {f₀ f₁ : C(W, orbitRel.Quotient G Y)}
    (Θ : EquivariantHomeomorph G (Pullback f₀) (Pullback f₁))
    (hΘ : ∀ p, Pullback.fst f₁ (Θ p) = Pullback.fst f₀ p) :
    ∃ H : ContinuousMap.Homotopy f₀ f₁,
      ∀ t w, orbitStructure G (H (t, w)) = orbitStructure G (f₀ w) := by
  classical
  -- the model `X = F₀*Y` of the mapping cylinder, `F₀ : W × I → W → Y/G`
  let F₀ : C(W × unitInterval, orbitRel.Quotient G Y) := f₀.comp ContinuousMap.fst
  let _ : MetrizableSpace (Pullback F₀) := IsEmbedding.subtypeVal.metrizableSpace
  have hXtype : HasOrbitTypesIn G S (Pullback F₀) := fun x => by
    rw [orbitTypeOf, Pullback.stabilizer_eq]
    exact hY.1 _
  have hXdim : HasCoveringDimLE (orbitRel.Quotient G (Pullback F₀)) n :=
    ((Pullback.orbitHomeomorph F₀).hasCoveringDimLE n).2 (hasCoveringDimLE_prod_unitInterval hW)
  -- the retraction `r : F₀*Y → f₀*Y`, `((w, t), y) ↦ (w, y)`
  let r : EquivariantMap G (Pullback F₀) (Pullback f₀) :=
    ⟨⟨fun x => Pullback.mk (Pullback.fst F₀ x).1 (Pullback.snd F₀ x) (Pullback.apply_fst x),
      Continuous.subtype_mk ((continuous_fst.comp (Pullback.fst F₀).continuous).prodMk
        (Pullback.snd F₀).continuous) _⟩, fun _ _ => rfl⟩
  let φ₀ : EquivariantMap G (Pullback F₀) Y := Pullback.sndEquivariantMap F₀
  let φ₁ : EquivariantMap G (Pullback F₀) Y :=
    (Pullback.sndEquivariantMap f₁).comp (Θ.toEquivariantMap.comp r)
  have hφ₀ : ∀ x, stabilizer G (φ₀ x) = stabilizer G x := fun x =>
    (Pullback.stabilizer_eq x).symm
  have hφ₁ : ∀ x, stabilizer G (φ₁ x) = stabilizer G x := fun x => by
    change stabilizer G (Pullback.snd f₁ (Θ (r x))) = _
    rw [← Pullback.stabilizer_eq, stabilizer_apply_eq_of_injective (f := ⇑Θ)
      Θ.toHomeomorph.injective Θ.map_smul, Pullback.stabilizer_eq, Pullback.stabilizer_eq x]
    rfl
  -- the two ends `t = 0` and `t = 1`
  let τ : Pullback F₀ → unitInterval := fun x => (Pullback.fst F₀ x).2
  have hτ : Continuous τ := continuous_snd.comp (Pullback.fst F₀).continuous
  let A : SubMulAction G (Pullback F₀) :=
    { carrier := {x | τ x = 0 ∨ τ x = 1}
      smul_mem' := fun _ _ hx => hx }
  have hA : IsClosed (A : Set (Pullback F₀)) :=
    (isClosed_singleton.union isClosed_singleton).preimage hτ
  have hclopen : IsClopen {a : A | τ a = 0} := by
    refine ⟨isClosed_singleton.preimage (hτ.comp continuous_subtype_val), ?_⟩
    have : {a : A | τ a = 0} = {a : A | τ a = 1}ᶜ := by
      ext a
      have h01 : (0 : unitInterval) ≠ 1 := fun h => zero_ne_one (congrArg Subtype.val h)
      exact ⟨fun h h' => h01 (h.symm.trans h'),
        fun h => (a.2 : τ a = 0 ∨ τ a = 1).resolve_right h⟩
    rw [this, isOpen_compl_iff]
    exact isClosed_singleton.preimage (hτ.comp continuous_subtype_val)
  let φ : EquivariantMap G A Y :=
    ⟨⟨fun a => if τ a = 0 then φ₀ a else φ₁ a, Continuous.if
      (fun a ha => by rw [hclopen.frontier_eq] at ha; exact absurd ha (notMem_empty a))
      (φ₀.continuous.comp continuous_subtype_val) (φ₁.continuous.comp continuous_subtype_val)⟩,
      fun g a => by
        change (if τ a = 0 then φ₀ (g • (a : Pullback F₀)) else φ₁ (g • (a : Pullback F₀))) =
          g • (if τ a = 0 then φ₀ a else φ₁ a)
        split_ifs
        · exact φ₀.map_smul g a
        · exact φ₁.map_smul g a⟩
  have hφ : PreservesOrbitStructure G (orbitStructure G) (orbitStructure G)
      (orbitSpaceMap φ φ.map_smul) := by
    refine (preservesOrbitStructure_orbitSpaceMap_iff _ _).2 fun a => ?_
    rw [orbitTypeOf, orbitTypeOf, SubMulAction.stabilizer_of_subMul]
    change OrbitType.mk (stabilizer G (if τ a = 0 then φ₀ a else φ₁ a)) = _
    split_ifs
    · rw [hφ₀]
    · rw [hφ₁]
  obtain ⟨ψ, hψ, hψφ⟩ := hY.2 (Pullback F₀) hXtype hXdim A hA φ hφ
  -- the homotopy `W × I ≈ X/G → Y/G` induced by `ψ`
  let e := Pullback.orbitHomeomorph F₀
  let Hf : C(unitInterval × W, orbitRel.Quotient G Y) :=
    ⟨fun p => orbitSpaceMap ψ ψ.map_smul (e.symm (p.2, p.1)),
      (continuous_orbitSpaceMap ψ.continuous ψ.map_smul).comp
        (e.symm.continuous.comp continuous_swap)⟩
  -- the point `((w, t), y)` of `X` over `(w, t)`
  let pt : W → unitInterval → Pullback F₀ := fun w t =>
    Pullback.mk (w, t) (f₀ w).out (Quotient.out_eq (f₀ w)).symm
  have hpt : ∀ w t, e.symm (w, t) = Quotient.mk _ (pt w t) := fun w t => by
    rw [Homeomorph.symm_apply_eq]
    rfl
  have hHf : ∀ w t, Hf (t, w) = Quotient.mk _ (ψ (pt w t)) := fun w t => by
    change orbitSpaceMap ψ ψ.map_smul (e.symm (w, t)) = _
    rw [hpt]
    rfl
  have h01 : (1 : unitInterval) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  refine ⟨⟨Hf, fun w => ?_, fun w => ?_⟩, fun t w => ?_⟩
  · change Hf (0, w) = f₀ w
    rw [hHf, hψφ ⟨pt w 0, Or.inl rfl⟩]
    change Quotient.mk _ (if τ (pt w 0) = 0 then φ₀ (pt w 0) else φ₁ (pt w 0)) = _
    simp only [show τ (pt w 0) = 0 from rfl, ↓reduceIte]
    exact Quotient.out_eq (f₀ w)
  · change Hf (1, w) = f₁ w
    rw [hHf, hψφ ⟨pt w 1, Or.inr rfl⟩]
    change Quotient.mk _ (if τ (pt w 1) = 0 then φ₀ (pt w 1) else φ₁ (pt w 1)) = _
    simp only [show τ (pt w 1) ≠ 0 from h01, ↓reduceIte]
    change Quotient.mk _ (Pullback.snd f₁ (Θ (r (pt w 1)))) = _
    rw [← Pullback.apply_fst, hΘ]
    rfl
  · change orbitStructure G (orbitSpaceMap ψ ψ.map_smul (e.symm (w, t))) = _
    rw [hψ, Pullback.orbitStructure_eq, e.apply_symm_apply]
    rfl

/-- **Theorem II.9.7(ii).** Let `G` be a compact Lie group, `Y` a metrizable `n`-universal
`G`-space of type `S` (for spaces of the universe `max v w`), and `W` a metrizable space with
`dim W ≤ n - 1`. For `f₀, f₁ : W → Y/G` inducing the same orbit structure on `W`, the pull-backs
`f₀*Y` and `f₁*Y` are equivalent over `W` if and only if `f₀` and `f₁` are homotopic through maps
preserving the orbit structure. "If" is Theorem II.7.4 (`W` is hereditarily paracompact). -/
theorem IsNUniversal.exists_equivariantHomeomorph_pullback_iff [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ContinuousSMul G Y] [MetrizableSpace Y]
    (hY : IsNUniversal.{max v w} G n S Y) {W : Type v} [TopologicalSpace W] [MetrizableSpace W]
    (hW : HasCoveringDimLT W n) {f₀ f₁ : C(W, orbitRel.Quotient G Y)}
    (_hf : ∀ w, orbitStructure G (f₀ w) = orbitStructure G (f₁ w)) :
    (∃ Θ : EquivariantHomeomorph G (Pullback f₀) (Pullback f₁),
        ∀ p, Pullback.fst f₁ (Θ p) = Pullback.fst f₀ p) ↔
      ∃ H : ContinuousMap.Homotopy f₀ f₁,
        ∀ t w, orbitStructure G (H (t, w)) = orbitStructure G (f₀ w) := by
  refine ⟨fun ⟨Θ, hΘ⟩ => hY.exists_homotopy_of_equivariantHomeomorph hW Θ hΘ,
    fun ⟨H, hH⟩ => ?_⟩
  exact exists_equivariantHomeomorph_pullback_of_homotopy hG
    HereditarilyParacompact.of_metrizableSpace (fun w => orbitStructure G (f₀ w)) H hH

end Universal

end TopComb
