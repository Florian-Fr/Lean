module

public import TopComb.Hom.CellSigns
public import TopComb.Hom.Cochain
public import TopComb.Hom.MorphismMaps

/-!
# Cellular chain maps in both arguments

Let `K` be a complex of products of simplices with factors indexed by `V` and vertices in `W`.

A map `f : W → W'` of the vertices sends a cell `η` to the cell `mapCell V f η` of the images of its
factors. On oriented chains it sends `η` to `ε • mapCell V f η`, where `ε` is the sign `mapSign f η`
of `f` on the factors, or to `0` if the dimension drops
(`ProductComplex.mapChain`). There is no condition on `f`.

An injective map `g : V → V'` of the indices sends a cell `η` with factors indexed by `V'` to the
cell `comapCell g W η` with the factors `η (g v)`. On oriented chains it sends `η` to
`ε • comapCell g W η` with the sign `ε = comapSign g η` of the permutation of the factors, or to `0`
if a factor that is omitted has positive dimension (`ProductComplex.comapChain`). For a map that is
not injective the dimension of cells can grow, and the map of spaces is not cellular.

* `ProductComplex.mapChain_f_cellChain`, `ProductComplex.comapChain_f_cellChain`: the formulas.
* `ProductComplex.mapChain_comp`, `ProductComplex.comapChain_comp`, `ProductComplex.mapChain_id`,
  `ProductComplex.comapChain_id`: the functor laws; `ProductComplex.mapChain_comp_comapChain`: the
  exchange law.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.6.1, p. 369.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory Limits Opposite TauCeti

namespace TopComb.ProductComplex

universe u v

variable {V V' V'' W W' W'' : Type u} [Fintype V] [Fintype V'] [Fintype V''] [LinearOrder V]
  [LinearOrder V'] [LinearOrder V''] [LinearOrder W] [LinearOrder W'] [LinearOrder W'']
  {R : Type v} [Ring R]

/-! ### Maps of the vertices -/

section Map

variable {K : ProductComplex V W} {L : ProductComplex V W'} {M : ProductComplex V W''} {f : W → W'}
  {n : ℕ}

variable (R K L f n) in
/-- The map of chains given by a map `f` of the vertices: the cell `η` goes to `mapCell V f η` with
the sign `mapSign f η`, or to `0` if the dimension drops. -/
def mapChainLin : (K.Cell n →₀ R) →ₗ[R] (L.Cell n →₀ R) :=
  Finsupp.linearCombination R fun η => mapSign f η.1 • cellChain R L n (mapCell V f η.1)

omit [LinearOrder V] in
theorem mapChainLin_cellChain {θ : V → NonemptyFinset W} (hθ : θ ∈ K) (hd : dim θ = n) :
    mapChainLin R K L f n (cellChain R K n θ) =
      mapSign f θ • cellChain R L n (mapCell V f θ) := by
  rw [cellChain_of_mem hθ hd, mapChainLin, Finsupp.linearCombination_single, one_smul]

omit [LinearOrder V] in
/-- The formula holds for cells of smaller dimension as well; then both sides are `0`. -/
theorem mapChainLin_cellChain_of_le {θ : V → NonemptyFinset W} (hθ : θ ∈ K) (hd : dim θ ≤ n) :
    mapChainLin R K L f n (cellChain R K n θ) =
      mapSign f θ • cellChain R L n (mapCell V f θ) := by
  rcases hd.eq_or_lt with h | h
  · exact mapChainLin_cellChain hθ h
  · rw [cellChain_of_notMem fun h' => h.ne h'.2, map_zero, cellChain_of_notMem, smul_zero]
    exact fun h' => ((dim_mapCell_le f θ).trans_lt h).ne h'.2

omit [LinearOrder V] [LinearOrder W] in
/-- The dimension drops if two elements of a factor have the same image. -/
theorem dim_mapCell_lt {η : V → NonemptyFinset W} {v : V} (h : ¬ Set.InjOn f (η v).1) :
    dim (mapCell V f η) < dim η := by
  have h₁ : #(mapCell V f η v).1 < #(η v).1 :=
    lt_of_le_of_ne card_image_le fun h' => h (card_image_iff.1 h')
  have h₂ := (mapCell V f η v).2.card_pos
  exact sum_lt_sum (fun _ _ => Nat.sub_le_sub_right card_image_le 1) ⟨v, mem_univ v, by omega⟩

omit [Fintype V] in
theorem mapCell_del {η : V → NonemptyFinset W} (hf : ∀ v, Set.InjOn f (η v).1) {v : V} {w : W}
    (h : 1 < #(η v).1) (hw : w ∈ (η v).1) :
    mapCell V f (del η v w) = del (mapCell V f η) v (f w) := by
  have h' : 1 < #(mapCell V f η v).1 := by
    rwa [mapCell_apply, NonemptyFinset.coe_image, card_image_of_injOn (hf v)]
  refine funext fun u => Subtype.ext ?_
  rw [coe_del h', mapCell_apply, NonemptyFinset.coe_image]
  split_ifs with hu
  · subst hu
    rw [coe_del_self h, mapCell_apply, NonemptyFinset.coe_image]
    ext y
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨fun h => hx (hf u hx' hw h), x, hx', rfl⟩
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨fun h => hy (congrArg f h), hx⟩, rfl⟩
  · rw [del_of_ne hu, mapCell_apply, NonemptyFinset.coe_image]

/-- The map of chains commutes with the boundary. -/
theorem cellBoundary_mapChainLin (h : ∀ η ∈ K, mapCell V f η ∈ L) (x : K.Cell (n + 1) →₀ R) :
    cellBoundary R L n (mapChainLin R K L f (n + 1) x) =
      mapChainLin R K L f n (cellBoundary R K n x) := by
  suffices h' : cellBoundary R L n ∘ₗ mapChainLin R K L f (n + 1) =
      mapChainLin R K L f n ∘ₗ cellBoundary R K n from LinearMap.congr_fun h' x
  refine cellChains_ext fun η => ?_
  have hdim : ∀ p ∈ facetIndex η.1, dim (del η.1 p.1 p.2) = n := fun p hp => by
    have := dim_del (mem_facetIndex.1 hp).2 (mem_facetIndex.1 hp).1
    have := η.2.2
    omega
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cellBoundary_single, map_sum,
    ← cellChain_coe, mapChainLin_cellChain η.2.1 η.2.2, map_zsmul,
    sum_congr rfl fun p hp => by
      rw [map_zsmul, mapChainLin_cellChain (K.lower (del_le _ _ _) η.2.1) (hdim p hp), smul_smul]]
  by_cases hf : ∀ v, Set.InjOn f (η.1 v).1
  · -- the image has the same dimension, and its facets are the images of the facets
    have hcard : ∀ u, #(mapCell V f η.1 u).1 = #(η.1 u).1 := fun u => card_image_of_injOn (hf u)
    have hd : dim (mapCell V f η.1) = n + 1 := by
      exact (sum_congr rfl fun u _ => by rw [hcard]).trans η.2.2
    rw [cellBoundary_cellChain (h _ η.2.1) hd, smul_sum]
    symm
    refine sum_bij (fun p _ => ⟨p.1, f p.2⟩) (fun p hp => ?_) (fun p hp q hq hpq => ?_)
      (fun q hq => ?_) fun p hp => ?_
    · rw [mem_facetIndex] at hp ⊢
      exact ⟨mem_image_of_mem f hp.1, (hcard _).symm ▸ hp.2⟩
    · obtain ⟨v, w⟩ := p
      obtain ⟨v', w'⟩ := q
      rw [mem_facetIndex] at hp hq
      obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 hpq
      exact congrArg _ (hf v hp.1 hq.1 (eq_of_heq h₂))
    · obtain ⟨v, w'⟩ := q
      rw [mem_facetIndex] at hq
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hq.1
      exact ⟨⟨v, w⟩, mem_facetIndex.2 ⟨hw, (hcard v) ▸ hq.2⟩, rfl⟩
    · rw [mem_facetIndex] at hp
      dsimp only
      rw [smul_smul, facetSign_mapCell hf hp.2 hp.1, mapCell_del hf hp.2 hp.1]
  · -- two elements of a factor have the same image: both sides vanish
    push Not at hf
    obtain ⟨v, hv⟩ := hf
    have hlt := dim_mapCell_lt hv
    rw [η.2.2] at hlt
    rw [cellChain_of_notMem fun h' => hlt.ne h'.2, map_zero, smul_zero]
    obtain ⟨a, b, ha, hb, hab, heq, hmax⟩ : ∃ a b, a ∈ (η.1 v).1 ∧ b ∈ (η.1 v).1 ∧ a < b ∧
        f a = f b ∧ ∀ y ∈ (η.1 v).1, y < b → f y = f b → y ≤ a := by
      obtain ⟨a, b, ha, hb, hab, heq⟩ : ∃ a b, a ∈ (η.1 v).1 ∧ b ∈ (η.1 v).1 ∧ a < b ∧
          f a = f b := by
        unfold Set.InjOn at hv
        push Not at hv
        obtain ⟨a, ha, b, hb, heq, hne⟩ := hv
        rcases hne.lt_or_gt with h' | h'
        · exact ⟨a, b, ha, hb, h', heq⟩
        · exact ⟨b, a, hb, ha, h', heq.symm⟩
      have hs : {y ∈ (η.1 v).1 | y < b ∧ f y = f b}.Nonempty :=
        ⟨a, mem_filter.2 ⟨ha, hab, heq⟩⟩
      obtain ⟨h₁, h₂, h₃⟩ := mem_filter.1 (max'_mem _ hs)
      exact ⟨_, b, h₁, hb, h₂, h₃, fun y hy h h' => le_max' _ _ (mem_filter.2 ⟨hy, h, h'⟩)⟩
    have hc : 1 < #(η.1 v).1 := one_lt_card.2 ⟨a, ha, b, hb, hab.ne⟩
    have hpa : (⟨v, a⟩ : Σ _ : V, W) ∈ facetIndex η.1 := mem_facetIndex.2 ⟨ha, hc⟩
    have hpb : (⟨v, b⟩ : Σ _ : V, W) ∈ facetIndex η.1 := mem_facetIndex.2 ⟨hb, hc⟩
    have hne : (⟨v, a⟩ : Σ _ : V, W) ≠ ⟨v, b⟩ := fun h' => hab.ne (by cases h'; rfl)
    symm
    rw [← sum_subset (s₁ := {⟨v, a⟩, ⟨v, b⟩}) (insert_subset hpa (singleton_subset_iff.2 hpb)),
      sum_pair hne]
    · dsimp only
      have hcell : mapCell V f (del η.1 v a) = mapCell V f (del η.1 v b) := by
        refine funext fun u => Subtype.ext ?_
        rw [mapCell_apply, mapCell_apply, NonemptyFinset.coe_image, NonemptyFinset.coe_image]
        rcases eq_or_ne u v with rfl | hu
        · rw [coe_del_self hc, coe_del_self hc]
          ext y
          simp only [mem_image, mem_erase]
          constructor
          · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
            by_cases hxb : x = b
            · exact ⟨a, ⟨hab.ne, ha⟩, by rw [heq, hxb]⟩
            · exact ⟨x, ⟨hxb, hx'⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
            by_cases hxa : x = a
            · exact ⟨b, ⟨hab.ne', hb⟩, by rw [← heq, hxa]⟩
            · exact ⟨x, ⟨hxa, hx'⟩, rfl⟩
        · rw [del_of_ne hu, del_of_ne hu]
      rw [facetSign_mul_mapSign_of_eq hc ha hb hab heq hmax, hcell, neg_smul, add_neg_cancel]
    · intro p hp hp'
      rw [cellChain_of_notMem, smul_zero]
      rintro ⟨-, h'⟩
      have h₁ : ¬ Set.InjOn f (del η.1 p.1 p.2 v).1 := by
        intro hinj
        have h₂ : ∀ x ∈ (η.1 v).1, p ≠ ⟨v, x⟩ → x ∈ (del η.1 p.1 p.2 v).1 := fun x hx hpx => by
          obtain ⟨u, w⟩ := p
          rcases eq_or_ne v u with rfl | hu
          · rw [coe_del_self hc]
            refine mem_erase.2 ⟨fun h => hpx (by rw [h]), hx⟩
          · rwa [del_of_ne hu]
        refine hab.ne (hinj (h₂ a ha fun h => hp' ?_) (h₂ b hb fun h => hp' ?_) heq)
        · exact mem_insert.2 (Or.inl h)
        · exact mem_insert.2 (Or.inr (mem_singleton.2 h))
      have := dim_mapCell_lt h₁
      rw [hdim p hp] at this
      omega

variable (R) in
/-- **The chain map of a map of the vertices.** -/
def mapChain (f : W → W') (h : ∀ η ∈ K, mapCell V f η ∈ L) :
    cellChainComplex R K ⟶ cellChainComplex R L where
  f n := ModuleCat.ofHom (mapChainLin R K L f n)
  comm' := by
    rintro _ n rfl
    rw [cellChainComplex_d, cellChainComplex_d]
    ext1
    exact LinearMap.ext fun x => cellBoundary_mapChainLin h x

/-- The image of a cell: the sign `mapSign f θ` times the cell `mapCell V f θ`, or `0` if the
dimension drops. -/
theorem mapChain_f_cellChain (h : ∀ η ∈ K, mapCell V f η ∈ L) {θ : V → NonemptyFinset W}
    (hθ : θ ∈ K) (hd : dim θ = n) :
    ((mapChain R f h).f n).hom (cellChain R K n θ) =
      mapSign f θ • cellChain R L n (mapCell V f θ) := mapChainLin_cellChain hθ hd

omit [LinearOrder V] in
theorem mapChainLin_id : mapChainLin R K K id n = LinearMap.id := by
  refine cellChains_ext fun η => ?_
  rw [LinearMap.id_apply, ← cellChain_coe, mapChainLin_cellChain η.2.1 η.2.2, mapSign_id, one_smul]
  exact congrArg _ (funext fun v => Subtype.ext image_id)

omit [LinearOrder V] in
theorem mapChainLin_comp {g : W' → W''} (hf : ∀ η ∈ K, mapCell V f η ∈ L) :
    mapChainLin R K M (g ∘ f) n = mapChainLin R L M g n ∘ₗ mapChainLin R K L f n := by
  refine cellChains_ext fun η => ?_
  have hcell : mapCell V (g ∘ f) η.1 = mapCell V g (mapCell V f η.1) :=
    funext fun v => Subtype.ext image_image.symm
  rw [LinearMap.comp_apply, ← cellChain_coe, mapChainLin_cellChain η.2.1 η.2.2,
    mapChainLin_cellChain η.2.1 η.2.2, map_zsmul]
  by_cases hd : dim (mapCell V f η.1) = n
  · rw [mapChainLin_cellChain (hf _ η.2.1) hd, smul_smul, hcell]
    by_cases hi : ∀ v, Set.InjOn (g ∘ f) (η.1 v).1
    · rw [mapSign_comp hi]
    · push Not at hi
      obtain ⟨v, hv⟩ := hi
      have := dim_mapCell_lt hv
      rw [hcell, η.2.2] at this
      rw [cellChain_of_notMem fun h => this.ne h.2, smul_zero, smul_zero]
  · have h₁ := dim_mapCell_le f η.1
    have h₂ := dim_mapCell_le g (mapCell V f η.1)
    have := η.2.2
    rw [cellChain_of_notMem fun h => hd h.2, map_zero, smul_zero, hcell,
      cellChain_of_notMem fun h => by have := h.2; omega, smul_zero]

theorem mapChain_id : mapChain R id (fun η hη => by
    rwa [show mapCell V id η = η from funext fun v => Subtype.ext image_id]) =
      𝟙 (cellChainComplex R K) :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext mapChainLin_id

theorem mapChain_comp {g : W' → W''} (hf : ∀ η ∈ K, mapCell V f η ∈ L)
    (hg : ∀ η ∈ L, mapCell V g η ∈ M) (hgf : ∀ η ∈ K, mapCell V (g ∘ f) η ∈ M) :
    mapChain R (g ∘ f) hgf = mapChain R f hf ≫ mapChain R g hg :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (mapChainLin_comp hf)

theorem cellAugmentation_mapChain (h : ∀ η ∈ K, mapCell V f η ∈ L) (x : K.Cell 0 →₀ R) :
    cellAugmentation R L (((mapChain R f h).f 0).hom x) = cellAugmentation R K x := by
  suffices h' : cellAugmentation R L ∘ₗ mapChainLin R K L f 0 = cellAugmentation R K from
    LinearMap.congr_fun h' x
  refine cellChains_ext fun η => ?_
  have hd := dim_mapCell_le f η.1
  have := η.2.2
  rw [LinearMap.comp_apply, ← cellChain_coe, mapChainLin_cellChain η.2.1 η.2.2,
    mapSign_of_dim_eq_zero f η.2.2, one_smul, cellAugmentation_cellChain (h _ η.2.1) (by omega),
    cellAugmentation_cellChain η.2.1 η.2.2]

end Map

/-! ### Maps of the factors -/

section Comap

variable {K : ProductComplex V' W} {L : ProductComplex V W} {g : V → V'} {n : ℕ}

variable (R K L g n) in
/-- The map of chains given by a map `g` of the indices: the cell `η` goes to `comapCell g W η` with
the sign `comapSign g η`, or to `0` if the dimension changes. -/
def comapChainLin : (K.Cell n →₀ R) →ₗ[R] (L.Cell n →₀ R) :=
  Finsupp.linearCombination R fun η => comapSign g η.1 • cellChain R L n (comapCell g W η.1)

omit [LinearOrder W] in
theorem comapChainLin_cellChain {θ : V' → NonemptyFinset W} (hθ : θ ∈ K) (hd : dim θ = n) :
    comapChainLin R K L g n (cellChain R K n θ) =
      comapSign g θ • cellChain R L n (comapCell g W θ) := by
  rw [cellChain_of_mem hθ hd, comapChainLin, Finsupp.linearCombination_single, one_smul]

omit [LinearOrder V] [LinearOrder V'] [LinearOrder W] in
theorem dim_comapCell_le (hg : Function.Injective g) (η : V' → NonemptyFinset W) :
    dim (comapCell g W η) ≤ dim η := by
  classical
  refine (sum_image (f := fun u => #(η u).1 - 1) hg.injOn).ge.trans ?_
  exact sum_le_sum_of_subset (subset_univ _)

omit [LinearOrder W] in
/-- The formula holds for cells of smaller dimension as well; then both sides are `0`. -/
theorem comapChainLin_cellChain_of_le (hg : Function.Injective g) {θ : V' → NonemptyFinset W}
    (hθ : θ ∈ K) (hd : dim θ ≤ n) :
    comapChainLin R K L g n (cellChain R K n θ) =
      comapSign g θ • cellChain R L n (comapCell g W θ) := by
  rcases hd.eq_or_lt with h | h
  · exact comapChainLin_cellChain hθ h
  · rw [cellChain_of_notMem fun h' => h.ne h'.2, map_zero, cellChain_of_notMem, smul_zero]
    exact fun h' => ((dim_comapCell_le hg θ).trans_lt h).ne h'.2

omit [LinearOrder V] [LinearOrder V'] [LinearOrder W] in
/-- The dimension drops if a factor of positive dimension is omitted. -/
theorem dim_comapCell_lt (hg : Function.Injective g) {η : V' → NonemptyFinset W} {u : V'}
    (hu : u ∉ Set.range g) (h : 1 < #(η u).1) : dim (comapCell g W η) < dim η := by
  classical
  refine (sum_image (f := fun u => #(η u).1 - 1) hg.injOn).ge.trans_lt ?_
  refine sum_lt_sum_of_subset (subset_univ _) (mem_univ u) (fun h' => ?_) (by omega)
    fun _ _ _ => Nat.zero_le _
  obtain ⟨v, -, rfl⟩ := mem_image.1 h'
  exact hu ⟨v, rfl⟩

omit [LinearOrder V] [LinearOrder V'] [LinearOrder W] in
theorem dim_comapCell (hg : Function.Injective g) {η : V' → NonemptyFinset W}
    (h : ∀ u, u ∉ Set.range g → #(η u).1 = 1) : dim (comapCell g W η) = dim η := by
  classical
  refine (sum_image (f := fun u => #(η u).1 - 1) hg.injOn).symm.trans ?_
  refine sum_subset (subset_univ _) fun u _ hu => ?_
  exact Nat.sub_eq_zero_of_le (h u fun ⟨v, hv⟩ => hu (mem_image.2 ⟨v, mem_univ _, hv⟩)).le

omit [Fintype V] [Fintype V'] in
theorem comapCell_del (hg : Function.Injective g) {η : V' → NonemptyFinset W} {v : V}
    (h : 1 < #(η (g v)).1) (w : W) :
    comapCell g W (del η (g v) w) = del (comapCell g W η) v w := by
  funext u
  rcases eq_or_ne u v with rfl | hu
  · exact Subtype.ext ((coe_del_self h w).trans
      (coe_del_self (η := comapCell g W η) h w).symm)
  · rw [comapCell_apply, del_of_ne hu, del_of_ne (hg.ne hu), comapCell_apply]

/-- The map of chains commutes with the boundary. -/
theorem cellBoundary_comapChainLin (hg : Function.Injective g)
    (h : ∀ η ∈ K, comapCell g W η ∈ L) (x : K.Cell (n + 1) →₀ R) :
    cellBoundary R L n (comapChainLin R K L g (n + 1) x) =
      comapChainLin R K L g n (cellBoundary R K n x) := by
  suffices h' : cellBoundary R L n ∘ₗ comapChainLin R K L g (n + 1) =
      comapChainLin R K L g n ∘ₗ cellBoundary R K n from LinearMap.congr_fun h' x
  refine cellChains_ext fun η => ?_
  have hdim : ∀ p ∈ facetIndex η.1, dim (del η.1 p.1 p.2) = n := fun p hp => by
    have := dim_del (mem_facetIndex.1 hp).2 (mem_facetIndex.1 hp).1
    have := η.2.2
    omega
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cellBoundary_single, map_sum,
    ← cellChain_coe, comapChainLin_cellChain η.2.1 η.2.2, map_zsmul,
    sum_congr rfl fun p hp => by
      rw [map_zsmul, comapChainLin_cellChain (K.lower (del_le _ _ _) η.2.1) (hdim p hp), smul_smul]]
  by_cases hη : ∀ u, u ∉ Set.range g → #(η.1 u).1 = 1
  · -- all facets are given by factors with index in the range of `g`
    rw [cellBoundary_cellChain (h _ η.2.1) ((dim_comapCell hg hη).trans η.2.2), smul_sum]
    refine sum_bij (fun p _ => ⟨g p.1, p.2⟩) (fun p hp => ?_) (fun p hp q hq hpq => ?_)
      (fun q hq => ?_) fun p hp => ?_
    · have hp' := mem_facetIndex.1 hp
      exact mem_facetIndex.2 hp'
    · obtain ⟨v, w⟩ := p
      obtain ⟨v', w'⟩ := q
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 hpq
      obtain rfl := hg h₁
      exact congrArg _ (eq_of_heq h₂)
    · obtain ⟨u, w⟩ := q
      have hq' := mem_facetIndex.1 hq
      by_cases hu : u ∈ Set.range g
      · obtain ⟨v, rfl⟩ := hu
        exact ⟨⟨v, w⟩, mem_facetIndex.2 hq', rfl⟩
      · exact absurd (hη u hu) hq'.2.ne'
    · have hp' := mem_facetIndex.1 hp
      dsimp only
      rw [smul_smul, comapCell_del hg hp'.2]
      exact congrArg (· • _) (facetSign_mul_comapSign hg hη hp'.2 hp'.1).symm
  · -- a factor of positive dimension is omitted: both sides vanish
    push Not at hη
    obtain ⟨u, hu, hne⟩ := hη
    have hc : 1 < #(η.1 u).1 := lt_of_le_of_ne (η.1 u).2.card_pos hne.symm
    have hlt := dim_comapCell_lt hg hu hc
    rw [η.2.2] at hlt
    rw [cellChain_of_notMem fun h' => hlt.ne h'.2, map_zero, smul_zero]
    have hzero : ∀ p ∈ facetIndex η.1, 1 < #(del η.1 p.1 p.2 u).1 →
        (facetSign η.1 p.1 p.2 * comapSign g (del η.1 p.1 p.2)) •
          cellChain R L n (comapCell g W (del η.1 p.1 p.2)) = 0 := fun p hp h' => by
      have := dim_comapCell_lt hg hu h'
      rw [hdim p hp] at this
      rw [cellChain_of_notMem fun h' => this.ne h'.2, smul_zero]
    symm
    by_cases h₂ : #(η.1 u).1 = 2
    · obtain ⟨a, b, hab, hs⟩ := card_eq_two.1 h₂
      have ha : a ∈ (η.1 u).1 := by simp [hs]
      have hb : b ∈ (η.1 u).1 := by simp [hs]
      have hne : (⟨u, a⟩ : Σ _ : V', W) ≠ ⟨u, b⟩ := fun h' => hab (by cases h'; rfl)
      have hsum : facetSign η.1 u a + facetSign η.1 u b = 0 := by
        have h₃ := facetSign_mul_of_card_eq_two hab hs
        have h₄ := facetSign_mul_self η.1 u b
        linear_combination facetSign η.1 u b * h₃ - facetSign η.1 u a * h₄
      have hcell : ∀ w, ∀ v, del η.1 u w (g v) = η.1 (g v) := fun w v =>
        del_of_ne (fun h' => hu ⟨v, h'⟩) w
      rw [← sum_subset (s₁ := {⟨u, a⟩, ⟨u, b⟩}) (insert_subset (mem_facetIndex.2 ⟨ha, hc⟩)
        (singleton_subset_iff.2 (mem_facetIndex.2 ⟨hb, hc⟩))), sum_pair hne]
      · dsimp only
        rw [show comapCell g W (del η.1 u a) = comapCell g W (del η.1 u b) from
            funext fun v => (hcell a v).trans (hcell b v).symm,
          comapSign_congr (η := del η.1 u a) (θ := del η.1 u b) fun v => by rw [hcell, hcell],
          ← add_smul, ← add_mul, hsum, zero_mul, zero_smul]
      · intro p hp hp'
        refine hzero p hp ?_
        obtain ⟨u', w⟩ := p
        rcases eq_or_ne u u' with rfl | hu'
        · have hw := (mem_facetIndex.1 hp).1
          simp only [hs, mem_insert, mem_singleton] at hw
          refine absurd ?_ hp'
          rcases hw with rfl | rfl <;> simp
        · rwa [del_of_ne hu']
    · refine sum_eq_zero fun p hp => hzero p hp ?_
      obtain ⟨u', w⟩ := p
      rcases eq_or_ne u u' with rfl | hu'
      · have : #(del η.1 u w u).1 + 1 = #(η.1 u).1 := card_del_self hc (mem_facetIndex.1 hp).1
        change 1 < #(del η.1 u w u).1
        omega
      · rwa [del_of_ne hu']

variable (R) in
/-- **The chain map of an injective map of the indices.** -/
def comapChain (g : V → V') (hg : Function.Injective g) (h : ∀ η ∈ K, comapCell g W η ∈ L) :
    cellChainComplex R K ⟶ cellChainComplex R L where
  f n := ModuleCat.ofHom (comapChainLin R K L g n)
  comm' := by
    rintro _ n rfl
    rw [cellChainComplex_d, cellChainComplex_d]
    ext1
    exact LinearMap.ext fun x => cellBoundary_comapChainLin hg h x

/-- The image of a cell: the sign `comapSign g θ` times the cell `comapCell g W θ`, or `0` if the
dimension drops. -/
theorem comapChain_f_cellChain (hg : Function.Injective g) (h : ∀ η ∈ K, comapCell g W η ∈ L)
    {θ : V' → NonemptyFinset W} (hθ : θ ∈ K) (hd : dim θ = n) :
    ((comapChain R g hg h).f n).hom (cellChain R K n θ) =
      comapSign g θ • cellChain R L n (comapCell g W θ) := comapChainLin_cellChain hθ hd

omit [LinearOrder W] in
theorem comapChainLin_id {K : ProductComplex V W} : comapChainLin R K K id n = LinearMap.id := by
  refine cellChains_ext fun η => ?_
  rw [LinearMap.id_apply, ← cellChain_coe, comapChainLin_cellChain η.2.1 η.2.2, comapSign_id,
    one_smul]
  rfl

omit [LinearOrder W] in
theorem comapChainLin_comp {J : ProductComplex V'' W} {g' : V' → V''}
    (hg' : Function.Injective g') (hg : Function.Injective g)
    (h : ∀ η ∈ J, comapCell g' W η ∈ K) :
    comapChainLin R J L (g' ∘ g) n = comapChainLin R K L g n ∘ₗ comapChainLin R J K g' n := by
  refine cellChains_ext fun η => ?_
  have hcell : comapCell (g' ∘ g) W η.1 = comapCell g W (comapCell g' W η.1) := rfl
  rw [LinearMap.comp_apply, ← cellChain_coe, comapChainLin_cellChain η.2.1 η.2.2,
    comapChainLin_cellChain η.2.1 η.2.2, map_zsmul, hcell]
  by_cases hd : dim (comapCell g' W η.1) = n
  · rw [comapChainLin_cellChain (h _ η.2.1) hd, smul_smul]
    by_cases hi : ∀ u, u ∉ Set.range g → #(comapCell g' W η.1 u).1 = 1
    · rw [comapSign_comp hg' hg η.1 hi]
    · push Not at hi
      obtain ⟨u, hu, hne⟩ := hi
      have := dim_comapCell_lt hg hu
        (lt_of_le_of_ne (comapCell g' W η.1 u).2.card_pos hne.symm)
      rw [cellChain_of_notMem fun h => by have := h.2; omega, smul_zero, smul_zero]
  · have h₁ := dim_comapCell_le hg' η.1
    have h₂ := dim_comapCell_le hg (comapCell g' W η.1)
    have := η.2.2
    rw [cellChain_of_notMem fun h => hd h.2, map_zero, smul_zero,
      cellChain_of_notMem fun h => by have := h.2; omega, smul_zero]

theorem comapChain_id {K : ProductComplex V W} :
    comapChain R id Function.injective_id (fun _ hη => hη) = 𝟙 (cellChainComplex R K) :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext comapChainLin_id

theorem comapChain_comp {J : ProductComplex V'' W} {g' : V' → V''}
    (hg' : Function.Injective g') (hg : Function.Injective g)
    (h' : ∀ η ∈ J, comapCell g' W η ∈ K) (h : ∀ η ∈ K, comapCell g W η ∈ L) :
    comapChain R (g' ∘ g) (hg'.comp hg) (fun η hη => h _ (h' η hη)) =
      comapChain R g' hg' h' ≫ comapChain R g hg h :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (comapChainLin_comp hg' hg h')

theorem cellAugmentation_comapChain (hg : Function.Injective g)
    (h : ∀ η ∈ K, comapCell g W η ∈ L) (x : K.Cell 0 →₀ R) :
    cellAugmentation R L (((comapChain R g hg h).f 0).hom x) = cellAugmentation R K x := by
  suffices h' : cellAugmentation R L ∘ₗ comapChainLin R K L g 0 = cellAugmentation R K from
    LinearMap.congr_fun h' x
  refine cellChains_ext fun η => ?_
  have hd := dim_comapCell_le hg η.1
  have := η.2.2
  rw [LinearMap.comp_apply, ← cellChain_coe, comapChainLin_cellChain η.2.1 η.2.2,
    comapSign_of_dim_eq_zero g η.2.2, one_smul, cellAugmentation_cellChain (h _ η.2.1) (by omega),
    cellAugmentation_cellChain η.2.1 η.2.2]

end Comap

/-! ### The two arguments -/

section Exchange

variable {K : ProductComplex V' W} {K₁ : ProductComplex V' W'} {K₂ : ProductComplex V W}
  {L : ProductComplex V W'} {f : W → W'} {g : V → V'} {n : ℕ}

/-- The signs of the two maps, on cells for which the dimension does not drop. -/
theorem mapSign_mul_comapSign {η : V' → NonemptyFinset W} (hf : ∀ u, Set.InjOn f (η u).1)
    (hg : Function.Injective g) (hη : ∀ u, u ∉ Set.range g → #(η u).1 = 1) :
    mapSign f η * comapSign g (mapCell V' f η) = comapSign g η * mapSign f (comapCell g W η) := by
  classical
  have h₀ : ∀ u, #(mapCell V' f η u).1 = #(η u).1 := fun u => by
    rw [mapCell_apply, NonemptyFinset.coe_image, card_image_of_injOn (hf u)]
  have h₁ : comapSign g (mapCell V' f η) = comapSign g η := by simp only [comapSign, h₀]
  have h₂ : mapSign f (comapCell g W η) = mapSign f η := by
    unfold mapSign
    congr 1
    refine (sum_image (f := fun u => inversions f (η u).1 fun _ _ => 1) hg.injOn).symm.trans ?_
    refine sum_subset (subset_univ _) fun u _ hu => ?_
    obtain ⟨x, hx⟩ := card_eq_one.1 (hη u fun ⟨v, hv⟩ => hu (mem_image.2 ⟨v, mem_univ _, hv⟩))
    simp [inversions, hx]
  rw [h₁, h₂, mul_comm]

/-- **The maps of chains in the two arguments commute.** -/
theorem comapChainLin_comp_mapChainLin (hg : Function.Injective g)
    (h₁ : ∀ η ∈ K, mapCell V' f η ∈ K₁) (h₂ : ∀ η ∈ K, comapCell g W η ∈ K₂) :
    comapChainLin R K₁ L g n ∘ₗ mapChainLin R K K₁ f n =
      mapChainLin R K₂ L f n ∘ₗ comapChainLin R K K₂ g n := by
  refine cellChains_ext fun η => ?_
  have hd := η.2.2
  have hl := comapChainLin_cellChain_of_le (R := R) (L := L) hg (h₁ _ η.2.1)
    ((dim_mapCell_le f η.1).trans hd.le)
  have hr := mapChainLin_cellChain_of_le (R := R) (L := L) (f := f) (h₂ _ η.2.1)
    ((dim_comapCell_le hg η.1).trans hd.le)
  have hl' : mapChainLin R K K₁ f n (Finsupp.single η 1) =
      mapSign f η.1 • cellChain R K₁ n (mapCell V' f η.1) := by
    rw [← cellChain_coe, mapChainLin_cellChain η.2.1 hd]
  have hr' : comapChainLin R K K₂ g n (Finsupp.single η 1) =
      comapSign g η.1 • cellChain R K₂ n (comapCell g W η.1) := by
    rw [← cellChain_coe, comapChainLin_cellChain η.2.1 hd]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hl', hr', map_zsmul, map_zsmul, hl, hr,
    smul_smul, smul_smul, mapCell_comapCell]
  by_cases h : dim (comapCell g W' (mapCell V' f η.1)) = n
  · rw [mapSign_mul_comapSign (fun u => ?_) hg fun u hu => ?_]
    · by_contra hu
      exact ((dim_comapCell_le hg _).trans_lt (dim_mapCell_lt hu)).ne (h.trans hd.symm)
    · by_contra hne
      refine ((dim_mapCell_le f (comapCell g W η.1)).trans_lt (dim_comapCell_lt hg hu
        (lt_of_le_of_ne (η.1 u).2.card_pos (Ne.symm hne)))).ne (Eq.trans ?_ (h.trans hd.symm))
      rw [mapCell_comapCell]
  · rw [cellChain_of_notMem fun h' => h h'.2, smul_zero, smul_zero]

theorem mapChain_comp_comapChain (hg : Function.Injective g)
    (h₁ : ∀ η ∈ K, mapCell V' f η ∈ K₁) (h₂ : ∀ η ∈ K, comapCell g W η ∈ K₂)
    (h₁' : ∀ η ∈ K₁, comapCell g W' η ∈ L) (h₂' : ∀ η ∈ K₂, mapCell V f η ∈ L) :
    mapChain R f h₁ ≫ comapChain R g hg h₁' = comapChain R g hg h₂ ≫ mapChain R f h₂' :=
  HomologicalComplex.hom_ext _ _ fun _ =>
    ModuleCat.hom_ext (comapChainLin_comp_mapChainLin hg h₁ h₂)

end Exchange

end TopComb.ProductComplex
