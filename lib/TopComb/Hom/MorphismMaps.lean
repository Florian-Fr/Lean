module

public import TopComb.Hom.Bridge

/-!
# Functoriality of the complexes of morphisms `Hom_M`

Let `M` be a set of maps `V → W`. The complex `Hom_M` (`morphismComplex M`) has as its cells the
products of simplices all of whose sections lie in `M`. Maps of `W` and injective maps into `V`
that are compatible with the sets of maps induce maps of these complexes.

* `mapMorphismComplex`: a map `f : W → W'` with `f ∘ φ ∈ M'` for all `φ ∈ M` induces a monotone map
  of the posets of cells `Hom_M → Hom_{M'}`.
* `comapMorphismComplex`: an injective map `g : V' → V` with `φ ∘ g ∈ M'` for all `φ ∈ M` induces a
  monotone map `Hom_M → Hom_{M'}`. For maps that are not injective this fails
  (`comapCell_notMem_morphismComplex`), as `φ ∘ g` takes equal values at identified elements. For
  the set of homomorphisms from a relation without loops the condition holds for every `g`, since
  it involves two elements of `V'` at a time (`TopComb.HomCell.comap`).
* `mapMorphismComplex_comp`, `comapMorphismComplex_comp`, `mapMorphismComplex_comap`: the functor
  laws and the exchange law; `congrMorphismComplex`: bijections of `V` and `W`, in particular
  automorphisms.
* `comapMorphismComplex_ne_self`: if `φ v ≠ φ (g v)` for all `φ ∈ M`, then `g` fixes no cell.
* `ProductComplex.pointMap`, `ProductComplex.pointComap`: the maps of the spaces of points for
  arbitrary complexes of products of simplices, and their compatibility with the homeomorphism of
  `TopComb.Hom.Bridge`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 9.24, p. 142;
  Remark 18.16, p. 319.
-/

@[expose] public section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb

open ProductComplex

variable {V V' V'' W W' W'' : Type*} {M : Set (V → W)}

/-! ### Cells -/

section Map

variable [DecidableEq W']

theorem mapCell_mem_morphismComplex {M' : Set (V → W')} {f : W → W'}
    (h : ∀ φ ∈ M, f ∘ φ ∈ M') {η : V → NonemptyFinset W} (hη : η ∈ morphismComplex M) :
    mapCell V f η ∈ morphismComplex M' := by
  intro ψ hψ
  choose φ hφ hφψ using fun v => mem_image.1 (hψ v)
  rw [← show f ∘ φ = ψ from funext hφψ]
  exact h φ (hη hφ)

/-- The map of cells `Hom_M → Hom_{M'}` induced by a map `f : W → W'` with `f ∘ φ ∈ M'` for all
`φ ∈ M`. -/
def mapMorphismComplex {M' : Set (V → W')} (f : W → W') (h : ∀ φ ∈ M, f ∘ φ ∈ M') :
    morphismComplex M →o morphismComplex M' where
  toFun η := ⟨mapCell V f η.1, mapCell_mem_morphismComplex h η.2⟩
  monotone' _ _ h := (mapCell V f).monotone h

@[simp] theorem coe_mapMorphismComplex {M' : Set (V → W')} (f : W → W') (h : ∀ φ ∈ M, f ∘ φ ∈ M')
    (η : morphismComplex M) : (mapMorphismComplex f h η).1 = mapCell V f η.1 := rfl

theorem mapMorphismComplex_id [DecidableEq W] :
    mapMorphismComplex id (fun _ hφ => hφ) = (OrderHom.id : morphismComplex M →o _) :=
  OrderHom.ext _ _ <| funext fun _ => Subtype.ext <| funext fun _ => Subtype.ext image_id

theorem mapMorphismComplex_comp [DecidableEq W''] {M' : Set (V → W')} {M'' : Set (V → W'')}
    {f : W → W'} {g : W' → W''} (hf : ∀ φ ∈ M, f ∘ φ ∈ M') (hg : ∀ φ ∈ M', g ∘ φ ∈ M'') :
    mapMorphismComplex (g ∘ f) (fun φ hφ => hg _ (hf φ hφ)) =
      (mapMorphismComplex g hg).comp (mapMorphismComplex f hf) :=
  OrderHom.ext _ _ <| funext fun _ => Subtype.ext <| funext fun _ =>
    Subtype.ext (image_image (f := f) (g := g)).symm

end Map

section Comap

theorem comapCell_mem_morphismComplex {M' : Set (V' → W)} {g : V' → V}
    (hg : Function.Injective g) (h : ∀ φ ∈ M, φ ∘ g ∈ M') {η : V → NonemptyFinset W}
    (hη : η ∈ morphismComplex M) : comapCell g W η ∈ morphismComplex M' := by
  classical
  intro ψ hψ
  obtain ⟨φ₀, hφ₀⟩ := sections_nonempty η
  have hφ : Function.extend g ψ φ₀ ∈ sections η := by
    intro v
    by_cases hv : ∃ v', g v' = v
    · obtain ⟨v', rfl⟩ := hv
      rw [hg.extend_apply]
      exact hψ v'
    · rw [Function.extend_apply' _ _ _ hv]
      exact hφ₀ v
  rw [← Function.extend_comp hg ψ φ₀]
  exact h _ (hη hφ)

/-- The map of cells `Hom_M → Hom_{M'}` induced by an injective map `g : V' → V` with
`φ ∘ g ∈ M'` for all `φ ∈ M`. -/
def comapMorphismComplex {M' : Set (V' → W)} (g : V' → V) (hg : Function.Injective g)
    (h : ∀ φ ∈ M, φ ∘ g ∈ M') : morphismComplex M →o morphismComplex M' where
  toFun η := ⟨comapCell g W η.1, comapCell_mem_morphismComplex hg h η.2⟩
  monotone' _ _ h := (comapCell g W).monotone h

@[simp] theorem coe_comapMorphismComplex {M' : Set (V' → W)} (g : V' → V)
    (hg : Function.Injective g) (h : ∀ φ ∈ M, φ ∘ g ∈ M') (η : morphismComplex M) :
    (comapMorphismComplex g hg h η).1 = comapCell g W η.1 := rfl

theorem comapMorphismComplex_id : comapMorphismComplex id Function.injective_id (fun _ hφ => hφ) =
    (OrderHom.id : morphismComplex M →o _) := rfl

theorem comapMorphismComplex_comp {M' : Set (V' → W)} {M'' : Set (V'' → W)} {g : V' → V}
    {g' : V'' → V'} (hg : Function.Injective g) (hg' : Function.Injective g')
    (h : ∀ φ ∈ M, φ ∘ g ∈ M') (h' : ∀ φ ∈ M', φ ∘ g' ∈ M'') :
    comapMorphismComplex (g ∘ g') (hg.comp hg') (fun φ hφ => h' _ (h φ hφ)) =
      (comapMorphismComplex g' hg' h').comp (comapMorphismComplex g hg h) := rfl

/-- For a map `g` that is not injective, the condition `φ ∘ g ∈ M'` for `φ ∈ M` does not suffice:
let `M` be the set of all maps from a point to `Bool` and `M'` the set of constant maps
`Bool → Bool`. -/
theorem comapCell_notMem_morphismComplex :
    ∃ (M : Set (Unit → Bool)) (M' : Set (Bool → Bool)) (g : Bool → Unit)
      (η : Unit → NonemptyFinset Bool), (∀ φ ∈ M, φ ∘ g ∈ M') ∧ η ∈ morphismComplex M ∧
        comapCell g Bool η ∉ morphismComplex M' := by
  refine ⟨Set.univ, {φ | φ false = φ true}, fun _ => (), fun _ => ⟨univ, univ_nonempty⟩,
    fun _ _ => rfl, fun _ _ => Set.mem_univ _, fun h => ?_⟩
  exact Bool.false_ne_true (h (show id ∈ sections _ from fun _ => mem_univ _))

/-- If `φ v ≠ φ (g v)` for all `φ ∈ M`, then the map induced by `g` fixes no cell. -/
theorem comapMorphismComplex_ne_self {g : V → V} (hg : Function.Injective g)
    (h : ∀ φ ∈ M, φ ∘ g ∈ M) {v : V} (hv : ∀ φ ∈ M, φ v ≠ φ (g v)) (η : morphismComplex M) :
    comapMorphismComplex g hg h η ≠ η := by
  intro heq
  obtain ⟨φ, hφ⟩ := sections_nonempty η.1
  have hne : v ≠ g v := fun h => hv φ (η.2 hφ) (congrArg φ h)
  obtain ⟨u, hu⟩ := (η.1 v).2
  have hu' : u ∈ (η.1 (g v)).1 := by
    have h' : η.1 (g v) = η.1 v := congrFun (congrArg Subtype.val heq) v
    rwa [h']
  obtain ⟨ψ, hψ, h₁, h₂⟩ := exists_section₂ η.1 hne hu hu'
  exact hv ψ (η.2 hψ) (h₁.trans h₂.symm)

end Comap

/-- The maps induced in the two arguments commute. -/
theorem mapMorphismComplex_comap [DecidableEq W'] {M₁ : Set (V' → W)} {M₂ : Set (V → W')}
    {M' : Set (V' → W')} {f : W → W'} {g : V' → V} (hg : Function.Injective g)
    (h₁ : ∀ φ ∈ M, φ ∘ g ∈ M₁) (h₁' : ∀ φ ∈ M₁, f ∘ φ ∈ M') (h₂ : ∀ φ ∈ M, f ∘ φ ∈ M₂)
    (h₂' : ∀ φ ∈ M₂, φ ∘ g ∈ M') :
    (mapMorphismComplex f h₁').comp (comapMorphismComplex g hg h₁) =
      (comapMorphismComplex g hg h₂').comp (mapMorphismComplex f h₂) := rfl

/-- Bijections `e` of the first sets and `e'` of the second sets such that `φ ∈ M` if and only if
`e' ∘ φ ∘ e⁻¹ ∈ M'` induce an isomorphism `Hom_M ≅ Hom_{M'}`. For `M = M'` this gives the actions of
automorphisms. -/
def congrMorphismComplex [DecidableEq W] [DecidableEq W'] {M' : Set (V' → W')} (e : V ≃ V')
    (e' : W ≃ W') (h : ∀ φ, φ ∈ M ↔ e' ∘ φ ∘ e.symm ∈ M') :
    morphismComplex M ≃o morphismComplex M' :=
  have h' (ψ : V' → W') (hψ : ψ ∈ M') : e'.symm ∘ ψ ∘ e ∈ M := by
    refine (h _).2 ?_
    convert hψ
    funext v
    simp
  OrderIso.ofHomInv
    ((mapMorphismComplex (M := {ψ | e' ∘ ψ ∈ M'}) e' fun _ hψ => hψ).comp
      (comapMorphismComplex e.symm e.symm.injective fun φ hφ => (h φ).1 hφ))
    ((mapMorphismComplex (M := {ψ | e'.symm ∘ ψ ∈ M}) e'.symm fun _ hψ => hψ).comp
      (comapMorphismComplex e e.injective fun ψ hψ => h' ψ hψ))
    (OrderHom.ext _ _ <| funext fun η => Subtype.ext <| funext fun v => Subtype.ext <| by
      ext w
      simp [mem_image])
    (OrderHom.ext _ _ <| funext fun η => Subtype.ext <| funext fun v => Subtype.ext <| by
      ext w
      simp [mem_image])

/-! ### Points -/

namespace ProductComplex

variable [Fintype W] {K : ProductComplex V W}

/-- The map of points induced by a map `g : V' → V`: restriction of the coordinates. -/
def pointComap {K' : ProductComplex V' W} (g : V' → V) (h : ∀ η ∈ K, comapCell g W η ∈ K') :
    C(K.pointSet, K'.pointSet) where
  toFun x := ⟨fun v => x.1 (g v), fun v => x.2.1 (g v), fun v => x.2.2.1 (g v), by
    obtain ⟨η, hη, hx⟩ := x.2.2.2
    exact ⟨_, h η hη, fun v => hx (g v)⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact (continuous_apply (g v)).comp continuous_subtype_val

@[simp] theorem coe_pointComap {K' : ProductComplex V' W} (g : V' → V)
    (h : ∀ η ∈ K, comapCell g W η ∈ K') (x : K.pointSet) (v : V') :
    (pointComap g h x).1 v = x.1 (g v) := rfl

variable [Fintype W'] [DecidableEq W']

/-- The map of points induced by a map `f : W → W'`: probability vectors are pushed forward. -/
def pointMap {K' : ProductComplex V W'} (f : W → W') (h : ∀ η ∈ K, mapCell V f η ∈ K') :
    C(K.pointSet, K'.pointSet) where
  toFun x := ⟨fun v w' => ∑ w ∈ univ.filter (fun w => f w = w'), x.1 v w,
    fun v w' => sum_nonneg fun w _ => x.2.1 v w,
    fun v => (sum_fiberwise univ f (x.1 v)).trans (x.2.2.1 v), by
      obtain ⟨η, hη, hx⟩ := x.2.2.2
      refine ⟨_, h η hη, fun v w' hw' => ?_⟩
      obtain ⟨w, hw, hne⟩ := exists_ne_zero_of_sum_ne_zero hw'
      exact mem_image.2 ⟨w, hx v w hne, (mem_filter.1 hw).2⟩⟩
  continuous_toFun := (continuous_pi fun v => continuous_pi fun _ =>
    continuous_finsetSum _ fun w _ =>
      (continuous_apply w).comp ((continuous_apply v).comp continuous_subtype_val)).subtype_mk _

@[simp] theorem coe_pointMap {K' : ProductComplex V W'} (f : W → W')
    (h : ∀ η ∈ K, mapCell V f η ∈ K') (x : K.pointSet) (v : V) (w' : W') :
    (pointMap f h x).1 v w' = ∑ w ∈ univ.filter (fun w => f w = w'), x.1 v w := rfl

omit [Fintype W'] [DecidableEq W'] in
/-- The homeomorphism of `TopComb.Hom.Bridge` is natural for maps of the index sets. -/
theorem toPointSet_comap {K' : ProductComplex V' W} [DecidableEq K'] (g : V' → V)
    (h : ∀ η ∈ K, comapCell g W η ∈ K') (F : K →o K') (hF : ∀ η, (F η).1 = comapCell g W η.1)
    (z : (orderComplex K).Realization) :
    toPointSet K' ((orderComplexMap F).realizationMap z) = pointComap g h (toPointSet K z) := by
  refine Subtype.ext (funext fun v => ?_)
  rw [coe_toPointSet, realizationMap_orderComplexMap_val, NonemptyFinset.mixture_mapDomain,
    coe_pointComap, coe_toPointSet]
  congr 1
  exact funext fun η => congrFun (hF η) v

/-- The homeomorphism of `TopComb.Hom.Bridge` is natural for injective maps of the sets of
vertices. -/
theorem toPointSet_map {K' : ProductComplex V W'} [DecidableEq K'] {f : W → W'}
    (hf : Function.Injective f) (h : ∀ η ∈ K, mapCell V f η ∈ K') (F : K →o K')
    (hF : ∀ η, (F η).1 = mapCell V f η.1) (z : (orderComplex K).Realization) :
    toPointSet K' ((orderComplexMap F).realizationMap z) = pointMap f h (toPointSet K z) := by
  refine Subtype.ext (funext fun v => funext fun w => ?_)
  rw [coe_toPointSet, realizationMap_orderComplexMap_val, NonemptyFinset.mixture_mapDomain,
    coe_pointMap, coe_toPointSet, NonemptyFinset.sum_filter_mixture hf]
  congr 1
  exact funext fun η => congrFun (hF η) v

end ProductComplex

end TopComb
