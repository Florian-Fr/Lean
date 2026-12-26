module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import TopComb.CohenMacaulay.Purity
public import TopComb.Connectivity.GlueReverse

/-!
# Rank selection in Cohen–Macaulay complexes

* `TopComb.IsAcyclicBelow.deletion`: let `W` be a set of vertices of `K` such that every face has at
  most one vertex in `W`. If the reduced homology of `K` and of the links of the vertices in `W`
  vanishes below a degree, the same holds for the subcomplex of the faces without vertices in `W`.
  The topological version is `TopComb.isConnBelow_poly_deletion_set`.
* `TopComb.IsCohenMacaulay.deletion`: if `K` is a pure Cohen–Macaulay complex such that every face
  of maximal dimension has exactly one vertex in `W`, the subcomplex of the faces without vertices
  in `W` is Cohen–Macaulay.
* `TopComb.IsCohenMacaulay.colorSelection`: **rank selection for balanced complexes.** Let the
  vertices of a pure Cohen–Macaulay complex of dimension `d` be coloured with `d + 1` colours such
  that different vertices of a face have different colours. For every set `S` of colours, the
  subcomplex of the faces with colours in `S` is Cohen–Macaulay.
* `TopComb.IsHomotopyCohenMacaulay.deletion`, `TopComb.IsHomotopyCohenMacaulay.colorSelection`: the
  same for homotopy Cohen–Macaulay complexes with finitely many vertices.

The statement for posets is in `TopComb.CohenMacaulay.Poset`. For shellability see
`TopComb.Shelling.RankSelection`.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* R. P. Stanley, *Balanced Cohen–Macaulay complexes*, Trans. Amer. Math. Soc. 249 (1979), 139–157.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open Finset Finsupp TopologicalSpace TauCeti TauCeti.PreAbstractSimplicialComplex
  PreAbstractSimplicialComplex

namespace TopComb

open SetChain

variable {ι : Type*} {R : Type*} [CommRing R]

/-! ### Removal of vertices from the chains -/

section Chains

variable [LinearOrder ι]

theorem exists_of_bd_apply_ne_zero {c : Finset ι →₀ R} {t : Finset ι} (h : bd R c t ≠ 0) :
    ∃ s, c s ≠ 0 ∧ ∃ v ∈ s, s.erase v = t := by
  rw [bd, linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at h
  obtain ⟨s, hs, hst⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.smul_apply, bdFace_apply] at hst
  obtain ⟨w, hw, hwt⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hst)
  exact ⟨s, Finsupp.mem_support_iff.1 hs, w, hw, by by_contra h; simp [h] at hwt⟩

/-- Let `z = ∂ y` for a chain `z` on faces without the vertex `x`. If the reduced homology of the
link of `x` vanishes in this degree, then `z = ∂ y'` for a chain `y'` on faces without the vertex
`x`. The faces of `y'` are faces of `y` or of the link of `x`. -/
theorem exists_bd_eq_of_link {S : Set (Finset ι)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {x : ι} {j : ℕ}
    (hx : Acyc R {t | x ∉ t ∧ insert x t ∈ S} j) {z y : Finset ι →₀ R}
    (hz : ∀ t, z t ≠ 0 → x ∉ t) (hy : supp R S (j + 1) y) (hby : bd R y = z) :
    ∃ y', supp R S (j + 1) y' ∧ bd R y' = z ∧
      ∀ t, y' t ≠ 0 → x ∉ t ∧ (y t ≠ 0 ∨ insert x t ∈ S) := by
  classical
  let y₀ := y.filter (x ∉ ·)
  let y₁ := y.filter fun s => ¬ x ∉ s
  have hsum : y₀ + y₁ = y := Finsupp.filter_add_filter_not y _
  have hy₀ : ∀ t, y₀ t ≠ 0 → x ∉ t ∧ y t ≠ 0 := fun t ht => by
    simpa [y₀, Finsupp.filter_apply] using ht
  have hy₁ : ∀ t, y₁ t ≠ 0 → x ∈ t ∧ y t ≠ 0 := fun t ht => by
    simpa [y₁, Finsupp.filter_apply] using ht
  rw [supp_iff] at hy
  have hbd : bd R y₁ = z - bd R y₀ := by rw [← hby, ← hsum, map_add, add_sub_cancel_left]
  obtain ⟨w, hw, hbw⟩ := hx (bd R y₁) (by
    rw [supp_iff]
    intro t ht
    have hxt : x ∉ t := by
      rw [hbd, Finsupp.sub_apply] at ht
      by_cases h : z t = 0
      · rw [h, zero_sub, neg_ne_zero] at ht
        obtain ⟨s, hs, v, -, rfl⟩ := exists_of_bd_apply_ne_zero ht
        exact fun h => (hy₀ s hs).1 (mem_of_mem_erase h)
      · exact hz t h
    obtain ⟨s, hs, v, hv, rfl⟩ := exists_of_bd_apply_ne_zero ht
    obtain ⟨hxs, hs⟩ := hy₁ s hs
    obtain ⟨hsS, hsj⟩ := hy s hs
    obtain rfl : x = v := by
      by_contra h
      exact hxt (mem_erase.2 ⟨h, hxs⟩)
    exact ⟨⟨hxt, by rwa [insert_erase hv]⟩, by rw [card_erase_of_mem hv, hsj]; rfl⟩) (bd_bd R _)
  rw [supp_iff] at hw
  have hor : ∀ t, (y₀ + w) t ≠ 0 → y₀ t ≠ 0 ∨ w t ≠ 0 := fun t ht => by
    by_contra! h
    exact ht (by rw [Finsupp.add_apply, h.1, h.2, add_zero])
  refine ⟨y₀ + w, (supp_iff R).2 fun t ht => ?_, ?_, fun t ht => ?_⟩
  · rcases hor t ht with h | h
    · exact hy t (hy₀ t h).2
    · exact ⟨hS _ (hw t h).1.2 _ (subset_insert x t), (hw t h).2⟩
  · rw [map_add, hbw, hbd, add_sub_cancel]
  · rcases hor t ht with h | h
    · exact ⟨(hy₀ t h).1, .inl (hy₀ t h).2⟩
    · exact ⟨(hw t h).1.1, .inr (hw t h).1.2⟩

/-- The version of `TopComb.exists_bd_eq_of_link` for a set `W` of vertices that has at most one
element in common with each face. -/
theorem acyc_of_link_of_subsingleton {S T : Set (Finset ι)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    {W : Set ι} (hT : ∀ t, t ∈ T ↔ t ∈ S ∧ ∀ v ∈ t, v ∉ W)
    (hW : ∀ s ∈ S, ∀ v ∈ s, ∀ w ∈ s, v ∈ W → w ∈ W → v = w) {j : ℕ} (hSj : Acyc R S j)
    (hlk : ∀ x ∈ W, Acyc R {t | x ∉ t ∧ insert x t ∈ S} j) : Acyc R T j := by
  intro z hz hbz
  rw [supp_iff] at hz
  have key : ∀ (A : Finset ι) (y : Finset ι →₀ R), supp R S (j + 1) y → bd R y = z →
      (∀ t, y t ≠ 0 → ∀ w ∈ t, w ∈ W → w ∈ A) → ∃ y, supp R T (j + 1) y ∧ bd R y = z := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro y hy hby hA
      rw [supp_iff] at hy
      exact ⟨y, (supp_iff R).2 fun t ht => ⟨(hT t).2 ⟨(hy t ht).1, fun v hv hvW =>
        notMem_empty v (hA t ht v hv hvW)⟩, (hy t ht).2⟩, hby⟩
    | insert x A _ ih =>
      intro y hy hby hA
      by_cases hx : x ∈ W
      · obtain ⟨y', hy', hby', h⟩ := exists_bd_eq_of_link hS (hlk x hx)
          (fun t ht hxt => ((hT t).1 (hz t ht).1).2 x hxt hx) hy hby
        refine ih y' hy' hby' fun t ht w hw hwW => ?_
        obtain ⟨hxt, h | h⟩ := h t ht
        · refine (mem_insert.1 (hA t h w hw hwW)).resolve_left ?_
          rintro rfl
          exact hxt hw
        · refine absurd (hW _ h x (mem_insert_self x t) w (mem_insert_of_mem hw) hx hwW) ?_
          rintro rfl
          exact hxt hw
      · refine ih y hy hby fun t ht w hw hwW => (mem_insert.1 (hA t ht w hw hwW)).resolve_left ?_
        rintro rfl
        exact hx hwW
  obtain ⟨y, hy, hby⟩ := hSj z ((supp_iff R).2 fun t ht => ⟨((hT t).1 (hz t ht).1).1, (hz t ht).2⟩)
    hbz
  exact key (y.support.biUnion id) y hy hby fun t ht w hw _ =>
    mem_biUnion.2 ⟨t, Finsupp.mem_support_iff.2 ht, hw⟩

end Chains

variable [DecidableEq ι] {K L : PreAbstractSimplicialComplex ι} {W : Set ι}

/-! ### Removal of a set of vertices -/

/-- Let `W` be a set of vertices such that every face of `K` has at most one vertex in `W`, and let
`L` be the subcomplex of the faces without vertices in `W`. If the reduced homology of `K` and of
the links of the vertices in `W` vanishes in the degrees below `m - 1`, the same holds for `L`. -/
theorem IsAcyclicBelow.deletion {m : ℕ} (hL : ∀ τ, τ ∈ L ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ W)
    (hW : ∀ τ ∈ K, ∀ v ∈ τ, ∀ w ∈ τ, v ∈ W → w ∈ W → v = w) (hK : IsAcyclicBelow R K m)
    (hlk : ∀ x ∈ W, {x} ∈ K → IsAcyclicBelow R (link K {x}) m) : IsAcyclicBelow R L m := by
  intro o j hj
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
  refine acyc_of_link_of_subsingleton augFaces_down (W := W) (fun t => ?_) ?_ (hK o j hj)
    fun x hx => ?_
  · rcases t.eq_empty_or_nonempty with rfl | ht
    · simp [empty_mem_augFaces]
    · rw [mem_augFaces_of_nonempty ht, mem_augFaces_of_nonempty ht, hL]
  · rintro s (rfl | hs) v hv
    · exact absurd hv (notMem_empty v)
    · exact hW s hs v hv
  · by_cases hxK : {x} ∈ K
    · convert hlk x hx hxK o j hj using 1
      ext t
      rw [Set.mem_ofPred_eq, mem_augFaces_link (.inr hxK), disjoint_singleton_right,
        union_comm, singleton_union]
    · intro z hz _
      have hz0 : z = 0 := by
        ext t
        by_contra h
        have := ((supp_iff R).1 hz t h).1.2
        exact hxK (singleton_mem_of_mem ((mem_augFaces_of_nonempty (insert_nonempty x t)).1 this)
          (mem_insert_self x t))
      exact ⟨0, supp_zero R _ _, by rw [map_zero, hz0]⟩

/-- The topological version of `TopComb.IsAcyclicBelow.deletion`, for a finite set `W`: if the space
of `K` and the spaces of the links of the vertices in `W` are `(m - 1)`-connected, the same holds for
`L`. -/
theorem isConnBelow_poly_deletion_set {ι : Type} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {W : Set ι} (hfin : W.Finite) {m : ℕ} (hW : ∀ τ ∈ K, ∀ v ∈ τ, ∀ w ∈ τ, v ∈ W → w ∈ W → v = w)
    (hK : IsConnBelow m (Nerve.Poly K))
    (hlk : ∀ x ∈ W, {x} ∈ K → IsConnBelow m (Nerve.Poly (link K {x})))
    {L : PreAbstractSimplicialComplex ι} (hL : ∀ τ, τ ∈ L ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ W) :
    IsConnBelow m (Nerve.Poly L) := by
  induction W, hfin using Set.Finite.induction_on generalizing L with
  | empty =>
    have : L = K := SetLike.ext fun τ => by simp [hL]
    rwa [this]
  | @insert a W ha _ ih =>
    -- the subcomplex of the faces without vertices in `W`
    let M : PreAbstractSimplicialComplex ι :=
      { faces := {τ | τ ∈ K ∧ ∀ v ∈ τ, v ∉ W}
        isRelLowerSet_faces := fun τ hτ => ⟨(K.isRelLowerSet_faces hτ.1).1, fun ρ hρ hne =>
          ⟨(K.isRelLowerSet_faces hτ.1).2 hρ hne, fun v hv => hτ.2 v (hρ hv)⟩⟩ }
    have hM : ∀ τ, τ ∈ M ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ W := fun _ => Iff.rfl
    have hMc := ih (fun τ hτ v hv w hw hvW hwW => hW τ hτ v hv w hw (.inr hvW) (.inr hwW))
      (fun x hx => hlk x (.inr hx)) hM
    have hLM : L = deletion M {a} := SetLike.ext fun τ => by
      rw [hL, mem_deletion, hM, singleton_subset_iff, and_assoc]
      refine and_congr_right fun _ => ⟨fun h => ⟨fun v hv hvW => h v hv (.inr hvW), fun hav =>
        h a hav (.inl rfl)⟩, ?_⟩
      rintro ⟨h, h'⟩ v hv (rfl | hvW)
      · exact h' hv
      · exact h v hv hvW
    rw [hLM]
    by_cases haK : {a} ∈ K
    · refine isConnBelow_poly_deletion M a hMc ?_
      have : link M {a} = link K {a} := SetLike.ext fun τ => by
        rw [mem_link_nonempty, mem_link_nonempty, hM]
        refine and_congr_right fun _ => and_congr_right fun hd => and_iff_left_of_imp ?_
        intro hτ v hv hvW
        have hav := hW _ hτ a (mem_union_right _ (mem_singleton_self a)) v hv (.inl rfl) (.inr hvW)
        exact ha (hav ▸ hvW)
      rw [this]
      exact hlk a (.inl rfl) haK
    · have : deletion M {a} = M := SetLike.ext fun τ => by
        rw [mem_deletion, singleton_subset_iff]
        exact and_iff_left_of_imp fun hτ hav => haK (singleton_mem_of_mem hτ.1 hav)
      rwa [this]

/-- The links of the subcomplex `L` of the faces without vertices in `W`. -/
theorem mem_link_deletion_set_iff (hL : ∀ τ, τ ∈ L ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ W) {σ : Finset ι}
    (hσ : σ ∈ augFaces L) (ρ : Finset ι) : ρ ∈ link L σ ↔ ρ ∈ link K σ ∧ ∀ v ∈ ρ, v ∉ W := by
  have hσW : ∀ v ∈ σ, v ∉ W := by
    rcases hσ with rfl | hσ
    · simp
    · exact ((hL σ).1 hσ).2
  rw [mem_link_nonempty, mem_link_nonempty, hL]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨h₁, h₂, h₃⟩, fun v hv => h₄ v (mem_union_left _ hv)⟩
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    exact ⟨h₁, h₂, h₃, fun v hv => (mem_union.1 hv).elim (h₄ v) (hσW v)⟩

/-- Let every face of `K` lie in a face with `d + 1` vertices one of which is in `W`, and let `L` be
the subcomplex of the faces without vertices in `W`. For a vertex `x` of the link of `σ` in `K`, the
link of `x` in the link of `σ` has faces with as many vertices as each face of the link of `σ` in
`L`. -/
theorem exists_mem_link_card_le {d : ℕ} (hL : ∀ τ, τ ∈ L ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ W)
    (hd : ∀ τ ∈ K, ∃ ρ ∈ K, τ ⊆ ρ ∧ ρ.card = d + 1 ∧ ∃ w ∈ ρ, w ∈ W) {σ τ : Finset ι}
    (hτ : τ ∈ link L σ) {x : ι} (hx : {x} ∈ link K σ) :
    σ ∪ {x} ∈ K ∧ link (link K σ) {x} = link K (σ ∪ {x}) ∧
      ∃ μ ∈ link K (σ ∪ {x}), τ.card ≤ μ.card := by
  obtain ⟨-, hdτ, hτσ⟩ := mem_link.1 hτ
  obtain ⟨ρ, hρ, hsub, hρd, w, hwρ, hwW⟩ := hd _ ((hL _).1 hτσ).1
  have hwτσ : w ∉ τ ∪ σ := fun h => ((hL _).1 hτσ).2 w h hwW
  have h₁ : τ.card + σ.card + 1 ≤ d + 1 := by
    rw [← card_union_of_disjoint hdτ, ← card_insert_of_notMem hwτσ, ← hρd]
    exact card_le_card (insert_subset hwρ hsub)
  obtain ⟨-, hxσ, hxσK⟩ := mem_link.1 hx
  obtain ⟨μ, hμ, hsubμ, hμd, -⟩ := hd _ hxσK
  have h₂ : (μ \ ({x} ∪ σ)).card = d - σ.card := by
    rw [card_sdiff_of_subset hsubμ, hμd, card_union_of_disjoint hxσ, card_singleton]
    omega
  have hpos := card_pos.2 ((L.link σ).isRelLowerSet_faces hτ).1
  have hne : (μ \ ({x} ∪ σ)).Nonempty := card_pos.1 (by omega)
  refine ⟨by rwa [union_comm], link_link hxσ.symm, μ \ ({x} ∪ σ), ?_, by omega⟩
  rw [mem_link_iff_of_nonempty hne, union_comm σ]
  exact ⟨sdiff_disjoint, by rwa [sdiff_union_of_subset hsubμ]⟩

/-- **Removal of a colour class.** Let `K` be a Cohen–Macaulay complex such that every face lies in
a face with `d + 1` vertices one of which is in `W`, and every face has at most one vertex in `W`.
The subcomplex `L` of the faces without vertices in `W` is Cohen–Macaulay. -/
theorem IsCohenMacaulay.deletion {d : ℕ} (h : IsCohenMacaulay R K)
    (hL : ∀ τ, τ ∈ L ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ W)
    (hW : ∀ τ ∈ K, ∀ v ∈ τ, ∀ w ∈ τ, v ∈ W → w ∈ W → v = w)
    (hd : ∀ τ ∈ K, ∃ ρ ∈ K, τ ⊆ ρ ∧ ρ.card = d + 1 ∧ ∃ w ∈ ρ, w ∈ W) : IsCohenMacaulay R L := by
  intro σ hσ τ hτ
  have hlk := mem_link_deletion_set_iff hL hσ
  have hσK : σ ∈ augFaces K := augFaces_mono (fun τ hτ => ((hL τ).1 hτ).1) hσ
  refine IsAcyclicBelow.deletion hlk (fun ρ hρ v hv w hw => hW ρ (link_le hρ) v hv w hw)
    (h σ hσK τ ((hlk τ).1 hτ).1) fun x _ hxK => ?_
  obtain ⟨hσx, he, μ, hμ, hc⟩ := exists_mem_link_card_le hL hd hτ hxK
  rw [he]
  exact (h _ (.inr hσx) μ hμ).mono hc

/-- **Removal of a colour class, homotopy version**, for complexes with finitely many vertices. -/
theorem IsHomotopyCohenMacaulay.deletion {ι : Type} [Finite ι] [DecidableEq ι]
    {K L : PreAbstractSimplicialComplex ι} {W : Set ι} {d : ℕ} (h : IsHomotopyCohenMacaulay K)
    (hL : ∀ τ, τ ∈ L ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ W)
    (hW : ∀ τ ∈ K, ∀ v ∈ τ, ∀ w ∈ τ, v ∈ W → w ∈ W → v = w)
    (hd : ∀ τ ∈ K, ∃ ρ ∈ K, τ ⊆ ρ ∧ ρ.card = d + 1 ∧ ∃ w ∈ ρ, w ∈ W) :
    IsHomotopyCohenMacaulay L := by
  intro σ hσ τ hτ
  have hlk := mem_link_deletion_set_iff hL hσ
  have hσK : σ ∈ augFaces K := augFaces_mono (fun τ hτ => ((hL τ).1 hτ).1) hσ
  refine isConnBelow_poly_deletion_set W.toFinite
    (fun ρ hρ v hv w hw => hW ρ (link_le hρ) v hv w hw) (h σ hσK τ ((hlk τ).1 hτ).1)
    (fun x _ hxK => ?_) hlk
  obtain ⟨hσx, he, μ, hμ, hc⟩ := exists_mem_link_card_le hL hd hτ hxK
  rw [he]
  exact (h _ (.inr hσx) μ hμ).mono (Nat.sub_le_sub_right hc 1)

/-! ### Balanced complexes -/

omit [DecidableEq ι] in
/-- Let `p` be a property of complexes that is preserved by the removal of a set `W` of vertices such
that every face has at most one vertex in `W` and lies in a face of maximal dimension with a vertex
in `W`. Then `p` is preserved by the selection of a set `S` of colours in a complex whose vertices
are coloured with the colours of a finite set `C`, such that different vertices of a face have
different colours and every face lies in a face that has all colours. -/
theorem of_colorSelection {κ : Type*} [DecidableEq κ] {c : ι → κ} {C : Finset κ}
    {p : PreAbstractSimplicialComplex ι → Prop}
    (hp : ∀ (K L : PreAbstractSimplicialComplex ι) (W : Set ι) (d : ℕ), p K →
      (∀ τ, τ ∈ L ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ W) →
      (∀ τ ∈ K, ∀ v ∈ τ, ∀ w ∈ τ, v ∈ W → w ∈ W → v = w) →
      (∀ τ ∈ K, ∃ ρ ∈ K, τ ⊆ ρ ∧ ρ.card = d + 1 ∧ ∃ w ∈ ρ, w ∈ W) → p L)
    (h : p K) (hinj : ∀ τ ∈ K, Set.InjOn c (τ : Set ι))
    (hC : ∀ τ ∈ K, ∃ ρ ∈ K, τ ⊆ ρ ∧ ρ.image c = C) (S : Set κ)
    (hL : ∀ τ, τ ∈ L ↔ τ ∈ K ∧ ∀ v ∈ τ, c v ∈ S) : p L := by
  classical
  induction hn : (C.filter (· ∉ S)).card using Nat.strong_induction_on generalizing K C with
  | _ n ih =>
    subst hn
    have hcol : ∀ τ ∈ K, ∀ v ∈ τ, c v ∈ C := fun τ hτ v hv => by
      obtain ⟨ρ, -, hsub, rfl⟩ := hC τ hτ
      exact mem_image_of_mem c (hsub hv)
    rcases (C.filter (· ∉ S)).eq_empty_or_nonempty with he | ⟨a, ha⟩
    · have : L = K := SetLike.ext fun τ => by
        rw [hL, and_iff_left_of_imp]
        intro hτ v hv
        by_contra hv'
        exact notMem_empty (c v) (he ▸ mem_filter.2 ⟨hcol τ hτ v hv, hv'⟩)
      rwa [this]
    · obtain ⟨haC, haS⟩ := mem_filter.1 ha
      -- the subcomplex of the faces without the colour `a`
      let M : PreAbstractSimplicialComplex ι :=
        { faces := {τ | τ ∈ K ∧ ∀ v ∈ τ, v ∉ c ⁻¹' {a}}
          isRelLowerSet_faces := fun τ hτ => ⟨(K.isRelLowerSet_faces hτ.1).1, fun ρ hρ hne =>
            ⟨(K.isRelLowerSet_faces hτ.1).2 hρ hne, fun v hv => hτ.2 v (hρ hv)⟩⟩ }
      have hM : ∀ τ, τ ∈ M ↔ τ ∈ K ∧ ∀ v ∈ τ, v ∉ c ⁻¹' {a} := fun _ => Iff.rfl
      have hpos : 0 < C.card := card_pos.2 ⟨a, haC⟩
      have hMp : p M := by
        refine hp K M _ (C.card - 1) h hM
          (fun τ hτ v hv w hw hva hwa => hinj τ hτ hv hw ?_) fun τ hτ => ?_
        · rw [Set.mem_preimage, Set.mem_singleton_iff] at hva hwa
          rw [hva, hwa]
        · obtain ⟨ρ, hρ, hsub, hρC⟩ := hC τ hτ
          refine ⟨ρ, hρ, hsub, ?_, ?_⟩
          · rw [← card_image_of_injOn (hinj ρ hρ), hρC]
            omega
          · obtain ⟨w, hw, hwa⟩ := mem_image.1 (hρC.symm ▸ haC)
            exact ⟨w, hw, hwa⟩
      refine ih _ (card_lt_card ?_) hMp (C := C.erase a) (fun τ hτ => hinj τ hτ.1) (fun τ hτ => ?_)
        (fun τ => ?_) rfl
      · refine ⟨filter_subset_filter _ (erase_subset a C), fun hsub => ?_⟩
        exact notMem_erase a C (mem_filter.1 (hsub ha)).1
      · obtain ⟨ρ, hρ, hsub, hρC⟩ := hC τ hτ.1
        have hsub' : τ ⊆ ρ.filter fun v => c v ≠ a := fun v hv =>
          mem_filter.2 ⟨hsub hv, hτ.2 v hv⟩
        refine ⟨ρ.filter fun v => c v ≠ a, ⟨?_, fun v hv => (mem_filter.1 hv).2⟩, hsub', ?_⟩
        · exact (K.isRelLowerSet_faces hρ).2 (filter_subset _ _)
            ((K.isRelLowerSet_faces hτ.1).1.mono hsub')
        · rw [← hρC]
          ext b
          simp only [mem_image, mem_filter, mem_erase]
          constructor
          · rintro ⟨v, ⟨hv, hva⟩, rfl⟩
            exact ⟨hva, v, hv, rfl⟩
          · rintro ⟨hb, v, hv, rfl⟩
            exact ⟨v, ⟨hv, hb⟩, rfl⟩
      · rw [hL, hM]
        constructor
        · rintro ⟨hτ, hτS⟩
          refine ⟨⟨hτ, fun v hv hva => haS ?_⟩, hτS⟩
          rw [← Set.mem_singleton_iff.1 hva]
          exact hτS v hv
        · rintro ⟨⟨hτ, -⟩, hτS⟩
          exact ⟨hτ, hτS⟩

/-- **Rank selection for balanced complexes.** Let `K` be a Cohen–Macaulay complex whose vertices
are coloured by `c` with the colours of a finite set `C`, such that different vertices of a face
have different colours and every face lies in a face that has all colours. For every set `S` of
colours, the restriction of `K` to the set of the vertices with colours in `S` is Cohen–Macaulay. -/
theorem IsCohenMacaulay.colorSelection {κ : Type*} [DecidableEq κ] {c : ι → κ} {C : Finset κ}
    (h : IsCohenMacaulay R K) (hinj : ∀ τ ∈ K, Set.InjOn c (τ : Set ι))
    (hC : ∀ τ ∈ K, ∃ ρ ∈ K, τ ⊆ ρ ∧ ρ.image c = C) (S : Set κ) :
    IsCohenMacaulay R (K.restrict (c ⁻¹' S)) := by
  rw [← isCohenMacaulay_map_iff Subtype.val_injective]
  exact of_colorSelection (p := IsCohenMacaulay R) (fun _ _ _ _ => IsCohenMacaulay.deletion) h hinj
    hC S fun τ => mem_map_restrict_iff K _ τ

/-- **Rank selection for balanced complexes, homotopy version**, for complexes with finitely many
vertices. -/
theorem IsHomotopyCohenMacaulay.colorSelection {ι : Type} [Finite ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {κ : Type*} [DecidableEq κ] {c : ι → κ} {C : Finset κ}
    (h : IsHomotopyCohenMacaulay K) (hinj : ∀ τ ∈ K, Set.InjOn c (τ : Set ι))
    (hC : ∀ τ ∈ K, ∃ ρ ∈ K, τ ⊆ ρ ∧ ρ.image c = C) (S : Set κ) :
    IsHomotopyCohenMacaulay (K.restrict (c ⁻¹' S)) := by
  rw [← isHomotopyCohenMacaulay_map_iff Subtype.val_injective]
  exact of_colorSelection (p := IsHomotopyCohenMacaulay)
    (fun _ _ _ _ => IsHomotopyCohenMacaulay.deletion) h hinj hC S
    fun τ => mem_map_restrict_iff K _ τ

end TopComb
