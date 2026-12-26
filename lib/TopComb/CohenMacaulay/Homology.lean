module

public import Mathlib.Logic.Small.Defs
public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
public import TopComb.Connectivity.Bridge
public import TopComb.Nerve.Polyhedron
public import TopComb.Simplicial.Homology.BlockJoin
public import TopComb.Simplicial.Homology.Bridge
public import TopComb.Simplicial.OrientedChains

/-!
# Complexes whose reduced homology vanishes in low degrees

For a precomplex `K` on a set of vertices `ι` (Mathlib's `PreAbstractSimplicialComplex`) and a
commutative ring `R`, `TopComb.IsAcyclicBelow R K m` says that the reduced simplicial homology
groups `H̃_{j-1}(K; R)` vanish for all `j < m`. For `m ≥ 1` this includes `H̃_{-1}(K; R) = 0`, that
is, `K` has a vertex. The simplicial homology is that of the chains `TopComb.SetChain` of sets of
vertices for a linear order of `ι`.

* `TopComb.acyc_iff_of_image`: the vanishing of the homology does not change under injective maps of
  the vertices; in particular it does not depend on the order of the vertices
  (`TopComb.isAcyclicBelow_iff`), and `TopComb.isAcyclicBelow_map_iff`.
* `TopComb.exists_contraction`: if `H̃_{j-1}(K; R) = 0` for all `j < m`, there is a contraction of
  the chain complex in these degrees.
* `TopComb.IsAcyclicBelow.ringHom`: if the homology with coefficients in `A` vanishes below a degree
  and there is a ring homomorphism `A → B`, then the homology with coefficients in `B` vanishes
  below this degree. This applies to `ℤ → R`.
* `TopComb.isAcyclicBelow_two_iff`: the homology vanishes in degrees `-1` and `0` if and only if `K`
  has a vertex and any two vertices are joined by a path of edges.
* `TopComb.isAcyclicBelow_of_isConnBelow`: **if the space of `K` is `(m - 1)`-connected, then the
  reduced homology of `K` vanishes in all degrees below `m`**, for every commutative ring.
-/

@[expose] public section

open Finset Finsupp TauCeti TopologicalSpace PreAbstractSimplicialComplex

universe u

namespace TopComb

open SetChain

/-! ### Change of the vertices -/

/-- Every set has a linear order. -/
theorem exists_linearOrder (ι : Type*) : Nonempty (LinearOrder ι) := by
  classical
  exact ⟨linearOrderOfSTO WellOrderingRel⟩

section Relabel

variable {α β : Type*} [oα : LinearOrder α] [oβ : LinearOrder β] (R : Type*) [CommRing R]

theorem chainMap_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (chainMap R f) := by
  rcases isEmpty_or_nonempty α with h | h
  · have key : ∀ c : Finset α →₀ R, c = single ∅ (c ∅) := fun c => by
      refine Finsupp.ext fun s => ?_
      rw [Finset.eq_empty_of_isEmpty s, single_eq_same]
    intro c d hcd
    rw [key c, key d] at hcd ⊢
    simp only [chainMap_single, sort_empty, List.map_nil, oriented_nil, smul_single_one] at hcd
    rw [Finsupp.single_injective _ hcd]
  · intro c d hcd
    have h := congrArg (chainMap R (Function.invFun f)) hcd
    rwa [chainMap_comp, chainMap_comp, Function.invFun_comp hf, chainMap_id, chainMap_id] at h

theorem exists_chainMap_eq {f : α → β} (hf : Function.Injective f) {S : Set (Finset α)}
    {T : Set (Finset β)} (hT : ∀ t ∈ T, ∃ s ∈ S, s.image f = t) {n : ℕ} {c : Finset β →₀ R}
    (hc : supp R T n c) : ∃ c', supp R S n c' ∧ chainMap R f c' = c := by
  suffices h : Finsupp.supported R R (faces T n) ≤
      (Finsupp.supported R R (faces S n)).map (chainMap R f) from h hc
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨t, ⟨ht, htn⟩, rfl⟩
  obtain ⟨s, hs, rfl⟩ := hT t ht
  have hs' : s ∈ faces S n := ⟨hs, by rw [← htn, card_image_of_injective _ hf]⟩
  have hl : ((s.sort (· ≤ ·)).map f).toFinset = s.image f := by
    ext x
    simp
  have hn := oriented_apply_toFinset_eq_or R ((sort_nodup s (· ≤ ·)).map hf)
  have he := oriented_eq_smul R ((s.sort (· ≤ ·)).map f)
  rw [hl] at hn he
  refine ⟨single s (oriented R ((s.sort (· ≤ ·)).map f) (s.image f)),
    Finsupp.single_mem_supported R _ hs', ?_⟩
  rw [chainMap_single, he, smul_smul]
  rcases hn with h | h <;> simp [h]

/-- The vanishing of the reduced homology does not change under an injective map of the
vertices. The orders of the two vertex sets are arbitrary. -/
theorem acyc_iff_of_image {f : α → β} (hf : Function.Injective f) {S : Set (Finset α)}
    {T : Set (Finset β)} (hT : ∀ t, t ∈ T ↔ ∃ s ∈ S, s.image f = t) {j : ℕ} :
    Acyc R T j ↔ Acyc R S j := by
  have hST : ∀ s ∈ S, s.image f ∈ T := fun s hs => (hT _).2 ⟨s, hs, rfl⟩
  constructor
  · intro h z hz hbz
    obtain ⟨y, hy, hby⟩ := h (chainMap R f z) (supp_chainMap R hf hST hz) (by
      rw [bd_chainMap R hf, hbz, map_zero])
    obtain ⟨y, hy', rfl⟩ := exists_chainMap_eq R hf (fun t ht => (hT t).1 ht) hy
    refine ⟨y, hy', chainMap_injective R hf ?_⟩
    rw [← bd_chainMap R hf, hby]
  · intro h z hz hbz
    obtain ⟨z, hz', rfl⟩ := exists_chainMap_eq R hf (fun t ht => (hT t).1 ht) hz
    obtain ⟨y, hy, hby⟩ := h z hz' (chainMap_injective R hf (by
      rw [← bd_chainMap R hf, hbz, map_zero]))
    exact ⟨chainMap R f y, supp_chainMap R hf hST hy, by rw [bd_chainMap R hf, hby]⟩

end Relabel

/-! ### Vanishing of the reduced homology below a degree -/

variable {ι : Type*} {R : Type*} [CommRing R] {K L : PreAbstractSimplicialComplex ι} {m : ℕ}

/-- The faces of a precomplex together with the empty set. For the complexes `Cx N` see
`TopComb.Expansion.faceSet`, and for complexes that contain all vertices
`TopComb.SetChain.cxFaces`. -/
def augFaces (K : PreAbstractSimplicialComplex ι) : Set (Finset ι) := {s | s = ∅ ∨ s ∈ K}

theorem mem_augFaces {s : Finset ι} : s ∈ augFaces K ↔ s = ∅ ∨ s ∈ K := Iff.rfl

theorem empty_mem_augFaces : ∅ ∈ augFaces K := .inl rfl

theorem mem_augFaces_of_nonempty {s : Finset ι} (hs : s.Nonempty) : s ∈ augFaces K ↔ s ∈ K :=
  or_iff_right hs.ne_empty

theorem augFaces_down : ∀ s ∈ augFaces K, ∀ t ⊆ s, t ∈ augFaces K := by
  rintro s (rfl | hs) t ht
  · exact .inl (subset_empty.1 ht)
  · exact t.eq_empty_or_nonempty.imp id fun h => (K.isRelLowerSet_faces hs).2 ht h

theorem augFaces_mono (h : K ≤ L) : augFaces K ⊆ augFaces L := fun _ hs => hs.imp id fun hs => h hs

variable (R K m) in
/-- The reduced homology groups `H̃_{j-1}(K; R)` vanish for all `j < m`. A cycle in degree `j - 1`
is a chain on the faces with `j` vertices. The linear order of the vertices, which gives the signs
of the boundary map, is arbitrary, see `TopComb.isAcyclicBelow_iff`. -/
def IsAcyclicBelow : Prop :=
  ∀ _ : LinearOrder ι, ∀ j < m, Acyc R (augFaces K) j

/-- The vanishing of the homology can be verified for one order of the vertices. -/
theorem isAcyclicBelow_iff [o : LinearOrder ι] :
    IsAcyclicBelow R K m ↔ ∀ j < m, Acyc R (augFaces K) j := by
  refine ⟨fun h => h o, fun h o' j hj => ?_⟩
  refine (@acyc_iff_of_image ι ι o o' R _ id Function.injective_id _ _ (fun t => ?_) j).2 (h j hj)
  simp

theorem IsAcyclicBelow.mono {n : ℕ} (h : IsAcyclicBelow R K m) (hn : n ≤ m) :
    IsAcyclicBelow R K n := fun o j hj => h o j (hj.trans_le hn)

@[simp]
theorem isAcyclicBelow_zero : IsAcyclicBelow R K 0 := fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- The vanishing of the homology does not change under injective maps of the vertices. -/
theorem isAcyclicBelow_map_iff {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) : IsAcyclicBelow R (K.map f) m ↔ IsAcyclicBelow R K m := by
  obtain ⟨oι⟩ := exists_linearOrder ι
  obtain ⟨oκ⟩ := exists_linearOrder κ
  obtain rfl := Subsingleton.elim ‹DecidableEq κ› oκ.toDecidableEq
  rw [isAcyclicBelow_iff, isAcyclicBelow_iff]
  refine forall₂_congr fun j _ => acyc_iff_of_image R hf fun t => ?_
  rw [mem_augFaces, mem_map_iff]
  constructor
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨∅, empty_mem_augFaces, image_empty _⟩
    · exact ⟨s, .inr hs, rfl⟩
  · rintro ⟨s, rfl | hs, rfl⟩
    · exact .inl (image_empty _)
    · exact .inr ⟨s, hs, rfl⟩

/-- The homology in the degrees below `m - 1` depends only on the faces with at most `m`
vertices. -/
theorem isAcyclicBelow_congr (h : ∀ s : Finset ι, s.card ≤ m → (s ∈ K ↔ s ∈ L)) :
    IsAcyclicBelow R K m ↔ IsAcyclicBelow R L m := by
  have key : ∀ {K L : PreAbstractSimplicialComplex ι},
      (∀ s : Finset ι, s.card ≤ m → (s ∈ K ↔ s ∈ L)) →
      IsAcyclicBelow R K m → IsAcyclicBelow R L m := by
    intro K L h hK o j hj z hz hbz
    have hs : ∀ {K L : PreAbstractSimplicialComplex ι},
        (∀ s : Finset ι, s.card ≤ m → (s ∈ K ↔ s ∈ L)) → ∀ {n : ℕ}, n ≤ m →
        ∀ {c : Finset ι →₀ R}, supp R (augFaces K) n c → supp R (augFaces L) n c := by
      intro K L h n hn c hc
      rw [supp_iff] at hc ⊢
      exact fun s hs => ⟨(hc s hs).1.imp id fun h' => (h s ((hc s hs).2.le.trans hn)).1 h',
        (hc s hs).2⟩
    obtain ⟨y, hy, hby⟩ := hK o j hj z (hs (fun s hs => (h s hs).symm) hj.le hz) hbz
    exact ⟨y, hs h hj hy, hby⟩
  exact ⟨key h, key fun s hs => (h s hs).symm⟩

/-- A complex with a vertex has no reduced homology in degree `-1`. -/
theorem isAcyclicBelow_one_of_mem {s : Finset ι} (hs : s ∈ K) : IsAcyclicBelow R K 1 := by
  intro o j hj
  obtain rfl : j = 0 := by omega
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hs).1
  exact acyc_zero R (.inr ((K.isRelLowerSet_faces hs).2 (singleton_subset_iff.2 hv)
    (singleton_nonempty v)))

/-- If the reduced homology in degree `-1` with coefficients in a nontrivial ring vanishes, the
complex has a vertex. -/
theorem IsAcyclicBelow.exists_mem [Nontrivial R] (h : IsAcyclicBelow R K 1) :
    ∃ v, {v} ∈ K := by
  obtain ⟨o⟩ := exists_linearOrder ι
  obtain ⟨y, hy, hby⟩ := isAcyclicBelow_iff.1 h 0 one_pos (single ∅ 1)
    (Finsupp.single_mem_supported R _ ⟨empty_mem_augFaces, card_empty⟩) (by simp [bd_single, bdFace])
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hby
    exact one_ne_zero (α := R) (by simpa using (DFunLike.congr_fun hby ∅).symm)
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hy0
  obtain ⟨hs, hs'⟩ := (supp_iff R).1 hy s hs
  obtain ⟨v, rfl⟩ := card_eq_one.1 hs'
  exact ⟨v, (mem_augFaces_of_nonempty (singleton_nonempty v)).1 hs⟩

/-! ### Contractions -/

section Contraction

variable {α : Type*} [LinearOrder α] {S : Set (Finset α)}

/-- Suppose that the chain-level operator `h` satisfies `∂ h s = s - h ∂ s` on the faces `s` of `S`
with fewer than `m` vertices. The same formula holds for all chains on these faces. -/
theorem bd_linearCombination_eq {h : Finset α → Finset α →₀ R}
    (h₂ : ∀ s ∈ S, s.card < m → bd R (h s) = single s 1 - linearCombination R h (bdFace R s))
    {n : ℕ} (hn : n < m) {c : Finset α →₀ R} (hc : supp R S n c) :
    bd R (linearCombination R h c) = c - linearCombination R h (bd R c) := by
  have hle : Finsupp.supported R R (faces S n) ≤ LinearMap.eqLocus (bd R ∘ₗ linearCombination R h)
      (LinearMap.id - linearCombination R h ∘ₗ bd R) := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, ⟨hs, hsn⟩, rfl⟩
    change bd R (linearCombination R h (single s 1)) =
      single s 1 - linearCombination R h (bd R (single s 1))
    rw [linearCombination_single, one_smul, bd_single_one, h₂ s hs (hsn ▸ hn)]
  exact hle hc

omit [LinearOrder α] in
theorem supp_linearCombination {h : Finset α → Finset α →₀ R}
    (h₁ : ∀ s ∈ S, s.card < m → supp R S (s.card + 1) (h s)) {n : ℕ} (hn : n < m)
    {c : Finset α →₀ R} (hc : supp R S n c) : supp R S (n + 1) (linearCombination R h c) := by
  rw [linearCombination_apply]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  obtain ⟨hs, hsn⟩ := (supp_iff R).1 hc s (Finsupp.mem_support_iff.1 hs)
  exact hsn ▸ h₁ s hs (hsn ▸ hn)

/-- **Contractions.** If the reduced homology of `S` vanishes in the degrees below `m - 1`, there is
a contraction of the chains in these degrees: a chain `h s` for every face `s` with fewer than `m`
vertices such that `∂ h s = s - h ∂ s`. The form for high degrees, over a field, is
`TopComb.Leray.exists_contraction`; with acyclic carriers and coefficients `ℤ/2` see
`TopComb.Expansion.exists_contraction`. -/
theorem exists_contraction (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hm : ∀ j < m, Acyc R S j) :
    ∃ h : Finset α → Finset α →₀ R,
      (∀ s ∈ S, s.card < m → supp R S (s.card + 1) (h s)) ∧
      (∀ s ∈ S, s.card < m → bd R (h s) = single s 1 - linearCombination R h (bdFace R s)) ∧
      ∀ s, m ≤ s.card → h s = 0 := by
  classical
  induction m with
  | zero => exact ⟨0, fun s _ hs => absurd hs (Nat.not_lt_zero _),
      fun s _ hs => absurd hs (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨h, h₁, h₂, h₃⟩ := ih fun j hj => hm j (hj.trans (Nat.lt_succ_self m))
    have hbd : ∀ s ∈ S, s.card = m → ∀ n, n + 1 = m → supp R S n (bdFace R s) := by
      intro s hs hsm n hn
      rw [← bd_single_one]
      exact supp_bd R hS (Finsupp.single_mem_supported R _ ⟨hs, hsm.trans hn.symm⟩)
    have hex : ∀ s : Finset α, ∃ y, s ∈ S → s.card = m → supp R S (m + 1) y ∧
        bd R y = single s 1 - linearCombination R h (bdFace R s) := by
      intro s
      by_cases hs : s ∈ S ∧ s.card = m
      · obtain ⟨hs, hsm⟩ := hs
        have hs₀ : supp R S m (single s 1 - linearCombination R h (bdFace R s)) := by
          refine supp_sub R (Finsupp.single_mem_supported R _ ⟨hs, hsm⟩) ?_
          rcases m.eq_zero_or_pos with rfl | hm₀
          · rw [card_eq_zero.1 hsm]
            simpa [bdFace] using supp_zero R S 0
          · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₀.ne'
            exact supp_linearCombination h₁ (Nat.lt_succ_self n) (hbd s hs hsm n rfl)
        obtain ⟨y, hy⟩ := hm m (Nat.lt_succ_self m) _ hs₀ (by
          rcases m.eq_zero_or_pos with rfl | hm₀
          · rw [card_eq_zero.1 hsm]
            simp [bdFace, bd_single]
          · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₀.ne'
            rw [map_sub, bd_linearCombination_eq h₂ (Nat.lt_succ_self n) (hbd s hs hsm n rfl),
              bd_single_one, bd_bdFace, map_zero, sub_zero, sub_self])
        exact ⟨y, fun _ _ => hy⟩
      · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hs⟩
    choose y hy using hex
    let g : Finset α → Finset α →₀ R := fun s => if s.card = m then y s else h s
    have hg : ∀ s ∈ S, s.card ≤ m →
        linearCombination R g (bdFace R s) = linearCombination R h (bdFace R s) := by
      intro s hs hsm
      rw [bdFace, map_sum, map_sum]
      refine sum_congr rfl fun v hv => ?_
      have : (s.erase v).card ≠ m := by
        have := card_erase_lt_of_mem hv
        omega
      simp [linearCombination_single, g, this]
    refine ⟨g, fun s hs hsm => ?_, fun s hs hsm => ?_, fun s hsm => ?_⟩
    · by_cases h' : s.card = m
      · simpa only [g, h', ite_true] using (hy s hs h').1
      · simpa only [g, h', ite_false] using h₁ s hs (by omega)
    · rw [hg s hs (by omega)]
      by_cases h' : s.card = m
      · simpa only [g, h', ite_true] using (hy s hs h').2
      · simpa only [g, h', ite_false] using h₂ s hs (by omega)
    · have h' : s.card ≠ m := by omega
      simpa only [g, h', ite_false] using h₃ s (by omega)

/-- A contraction in the degrees below `m - 1` shows that the homology vanishes there. -/
theorem acyc_of_contraction {h : Finset α → Finset α →₀ R}
    (h₁ : ∀ s ∈ S, s.card < m → supp R S (s.card + 1) (h s))
    (h₂ : ∀ s ∈ S, s.card < m → bd R (h s) = single s 1 - linearCombination R h (bdFace R s))
    {j : ℕ} (hj : j < m) : Acyc R S j := fun z hz hbz =>
  ⟨linearCombination R h z, supp_linearCombination h₁ hj hz, by
    rw [bd_linearCombination_eq h₂ hj hz, hbz, map_zero, sub_zero]⟩

end Contraction

/-! ### Change of coefficients -/

section RingHom

variable {A B : Type*} [CommRing A] [CommRing B] {α : Type*}

/-- The change of coefficients of chains. -/
noncomputable def mapCoeff (φ : A →+* B) (c : Finset α →₀ A) : Finset α →₀ B :=
  c.mapRange φ (map_zero φ)

theorem mapCoeff_add (φ : A →+* B) (c d : Finset α →₀ A) :
    mapCoeff φ (c + d) = mapCoeff φ c + mapCoeff φ d := Finsupp.mapRange_add (map_add φ) c d

theorem mapCoeff_single (φ : A →+* B) (s : Finset α) (a : A) :
    mapCoeff φ (single s a) = single s (φ a) := Finsupp.mapRange_single

theorem mapCoeff_smul (φ : A →+* B) (a : A) (c : Finset α →₀ A) :
    mapCoeff φ (a • c) = φ a • mapCoeff φ c := by
  ext s
  simp [mapCoeff]

theorem mapCoeff_sub (φ : A →+* B) (c d : Finset α →₀ A) :
    mapCoeff φ (c - d) = mapCoeff φ c - mapCoeff φ d := Finsupp.mapRange_sub (map_sub φ) c d

theorem mapCoeff_linearCombination (φ : A →+* B) (h : Finset α → Finset α →₀ A)
    (c : Finset α →₀ A) : mapCoeff φ (linearCombination A h c) =
      linearCombination B (fun s => mapCoeff φ (h s)) (mapCoeff φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [mapCoeff]
  | add c d hc hd => simp only [map_add, mapCoeff_add, hc, hd]
  | single s a => simp only [linearCombination_single, mapCoeff_single, mapCoeff_smul]

variable [LinearOrder α]

theorem mapCoeff_bdFace (φ : A →+* B) (s : Finset α) :
    mapCoeff φ (bdFace A s) = bdFace B s := by
  ext t
  rw [mapCoeff, mapRange_apply, bdFace_apply, bdFace_apply, map_sum]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [sgn]

theorem mapCoeff_bd (φ : A →+* B) (c : Finset α →₀ A) :
    mapCoeff φ (bd A c) = bd B (mapCoeff φ c) := by
  rw [bd, mapCoeff_linearCombination, bd]
  simp only [mapCoeff_bdFace]

/-- **Change of coefficients.** If the reduced homology of `K` with coefficients in `A` vanishes
below a degree, the same holds for the coefficients `B` for every ring homomorphism `A → B`. -/
theorem IsAcyclicBelow.ringHom (φ : A →+* B) (h : IsAcyclicBelow A K m) :
    IsAcyclicBelow B K m := by
  intro o j hj
  obtain ⟨h, h₁, h₂, -⟩ := exists_contraction augFaces_down (h o)
  refine acyc_of_contraction (h := fun s => mapCoeff φ (h s)) (fun s hs hsm => ?_)
    (fun s hs hsm => ?_) hj
  · have := h₁ s hs hsm
    rw [supp_iff] at this ⊢
    refine fun t ht => this t fun h' => ht ?_
    rw [mapCoeff, mapRange_apply, h', map_zero]
  · rw [← mapCoeff_bd, h₂ s hs hsm, mapCoeff_sub, mapCoeff_linearCombination, mapCoeff_bdFace,
      mapCoeff_single, map_one]

/-- Vanishing of the integral reduced homology below a degree implies vanishing for every
commutative ring of coefficients. -/
theorem IsAcyclicBelow.of_int (h : IsAcyclicBelow ℤ K m) : IsAcyclicBelow R K m :=
  h.ringHom (Int.castRingHom R)

end RingHom

/-! ### Degree zero -/

section Connected

theorem singleton_mem_of_mem {s : Finset ι} (hs : s ∈ K) {v : ι} (hv : v ∈ s) : {v} ∈ K :=
  (K.isRelLowerSet_faces hs).2 (singleton_subset_iff.2 hv) (singleton_nonempty v)

variable [DecidableEq ι]

/-- If any two vertices of `K` are joined by a path of edges, `K` has no reduced homology in degree
`0`. -/
theorem isAcyclicBelow_two_of_reflTransGen {r : ι} (hr : {r} ∈ K)
    (h : ∀ v, {v} ∈ K → Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) r v) :
    IsAcyclicBelow R K 2 := by
  intro o j hj
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact isAcyclicBelow_one_of_mem hr o 0 one_pos
  have hpath : ∀ v, Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) r v →
      ∃ y, supp R (augFaces K) 2 y ∧ bd R y = single {v} 1 - single {r} 1 := by
    intro v hv
    induction hv with
    | refl => exact ⟨0, supp_zero R _ _, by simp⟩
    | @tail a b _ hab ih =>
      obtain ⟨y, hy, hby⟩ := ih
      rcases lt_trichotomy a b with h | rfl | h
      · refine ⟨y + single {a, b} 1, supp_add R hy (Finsupp.single_mem_supported R _
          ⟨.inr hab, card_pair h.ne⟩), ?_⟩
        rw [map_add, hby, bd_single_one, bdFace_pair R h]
        abel
      · exact ⟨y, hy, hby⟩
      · refine ⟨y - single {b, a} 1, supp_sub R hy (Finsupp.single_mem_supported R _
          ⟨.inr (by rwa [pair_comm]), card_pair h.ne⟩), ?_⟩
        rw [map_sub, hby, bd_single_one, bdFace_pair R h]
        abel
  -- the chains `c` for which `c - ε(c) r` is a boundary
  have hle : Finsupp.supported R R (faces (augFaces K) 1) ≤
      ((Finsupp.supported R R (faces (augFaces K) 2)).map (bd R)).comap
        (LinearMap.id - (lsingle {r}) ∘ₗ linearCombination R fun _ => (1 : R)) := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
    obtain ⟨v, rfl⟩ := card_eq_one.1 hs'
    have hv := (mem_augFaces_of_nonempty (singleton_nonempty v)).1 hs
    obtain ⟨y, hy, hby⟩ := hpath v (h v hv)
    exact ⟨y, hy, by simp [hby]⟩
  intro z hz hbz
  obtain ⟨y, hy, hby⟩ := hle hz
  refine ⟨y, hy, hby.trans ?_⟩
  have hε : linearCombination R (fun _ : Finset ι => (1 : R)) z = 0 := by
    have hle : Finsupp.supported R R (faces (augFaces K) 1) ≤ LinearMap.eqLocus
        (linearCombination R fun _ => (1 : R)) (Finsupp.lapply ∅ ∘ₗ bd R) := by
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
      obtain ⟨v, rfl⟩ := card_eq_one.1 hs'
      simp [bd_single_singleton]
    rw [show linearCombination R (fun _ : Finset ι => (1 : R)) z = bd R z ∅ from hle hz, hbz]
    rfl
  change z - single {r} (linearCombination R (fun _ => (1 : R)) z) = z
  rw [hε, single_zero, sub_zero]

/-- If the reduced homology of `K` with coefficients in a nontrivial ring vanishes in degree `0`,
any two vertices of `K` are joined by a path of edges. -/
theorem IsAcyclicBelow.reflTransGen [Nontrivial R] (h : IsAcyclicBelow R K 2) {v w : ι}
    (hv : {v} ∈ K) (hw : {w} ∈ K) :
    Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) v w := by
  obtain ⟨o⟩ := exists_linearOrder ι
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
  obtain ⟨y, hy, hby⟩ := isAcyclicBelow_iff.1 h 1 one_lt_two (single {w} 1 - single {v} 1)
    (supp_sub R (Finsupp.single_mem_supported R _ ⟨.inr hw, card_singleton w⟩)
      (Finsupp.single_mem_supported R _ ⟨.inr hv, card_singleton v⟩)) (by
      rw [map_sub, bd_single_singleton, bd_single_singleton, sub_self])
  classical
  -- the sum of the coefficients of the vertices that are reachable from `v`
  let φ : (Finset ι →₀ R) →ₗ[R] R := linearCombination R fun s =>
    if ∃ u, s = {u} ∧ Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) v u then 1 else 0
  have hφ : ∀ u, φ (single {u} 1) =
      if Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) v u then 1 else 0 := by
    intro u
    simp [φ, linearCombination_single]
  have hle : Finsupp.supported R R (faces (augFaces K) 2) ≤ LinearMap.ker (φ ∘ₗ bd R) := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
    have hsK := (mem_augFaces_of_nonempty (card_pos.1 (by omega))).1 hs
    have key : ∀ a b, a < b → ({a, b} : Finset ι) ∈ K → φ (bdFace R {a, b}) = 0 := by
      intro a b hab hs
      have : Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) v a ↔
          Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) v b := by
        refine ⟨fun h => h.tail ?_, fun h => h.tail ?_⟩
        · exact hs
        · rwa [pair_comm]
      rw [bdFace_pair R hab, map_sub, hφ, hφ, sub_eq_zero]
      simp only [this]
    change φ (bd R (single s 1)) = 0
    rw [bd_single_one]
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hs'
    rcases hab.lt_or_gt with h | h
    · exact key a b h hsK
    · rw [pair_comm] at hsK ⊢
      exact key b a h hsK
  by_contra hvw
  have h₁ : φ (bd R y) = 0 := hle hy
  have h₂ : Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) v v := .refl
  rw [hby, map_sub, hφ, hφ] at h₁
  simp [hvw, h₂] at h₁

/-- The homology of `K` vanishes in the degrees `-1` and `0` if and only if `K` has a vertex and any
two vertices are joined by a path of edges. -/
theorem isAcyclicBelow_two_iff [Nontrivial R] : IsAcyclicBelow R K 2 ↔
    (∃ v, {v} ∈ K) ∧ ∀ v w, {v} ∈ K → {w} ∈ K →
      Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) v w := by
  constructor
  · intro h
    exact ⟨(h.mono one_le_two).exists_mem, fun _ _ => h.reflTransGen⟩
  · rintro ⟨⟨v, hv⟩, h⟩
    exact isAcyclicBelow_two_of_reflTransGen hv fun w hw => h v w hv hw

end Connected

/-! ### Highly connected complexes -/

section Connectivity

/-- For a complex `K` on a set of vertices in `Type` whose realization is `(m - 1)`-connected, the
reduced integral homology vanishes in all degrees below `m`. -/
theorem isAcyclicBelow_int_of_realization {α : Type} (K : AbstractSimplicialComplex α)
    (h : IsConnBelow m K.Realization) :
    IsAcyclicBelow ℤ K.toPreAbstractSimplicialComplex (m + 1) := by
  classical
  obtain ⟨x⟩ := h.1
  obtain ⟨r, -⟩ := K.exists_mem_openStarRealization x
  have hr : {r} ∈ K := K.singleton_mem r
  intro o j hj
  match j with
  | 0 => exact isAcyclicBelow_one_of_mem hr o 0 one_pos
  | 1 =>
    have : PathConnectedSpace K.Realization :=
      ((isConnBelow_one_iff _).1 (h.mono (by omega))).2
    refine isAcyclicBelow_two_of_reflTransGen (r := r) hr (fun v _ => ?_) o 1 one_lt_two
    obtain ⟨p⟩ := K.nonempty_edgePath_of_pathConnectedSpace_realization r v
    induction p with
    | nil => exact .refl
    | cons h p ih =>
      obtain ⟨σ, hσ, hu, hv⟩ := (AbstractSimplicialComplex.isEdge_iff K).1 h
      exact .head ((K.isRelLowerSet_faces hσ).2 (insert_subset hu (singleton_subset_iff.2 hv))
        (insert_nonempty _ _)) (ih (K.singleton_mem _) (K.singleton_mem _))
  | k + 2 =>
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact (isZero_singularHomology_iff_hZero ℤ k).1
      (IsConnBelow.isZero_homology h (j := k + 1) (by omega) (by omega))

/-- **Highly connected complexes have no homology in low degrees.** If the space of `K` is
`(m - 1)`-connected, then for every commutative ring `R` the reduced homology groups `H̃_i(K; R)`
vanish for all `i < m`. The vertex set may be any set that is small, for instance finite or
countable, or in `Type`. -/
theorem isAcyclicBelow_of_isConnBelow [Small.{0} ι] (h : IsConnBelow m (Nerve.Poly K)) :
    IsAcyclicBelow R K (m + 1) := by
  classical
  refine IsAcyclicBelow.of_int ?_
  let e := equivShrink.{0} ι
  rw [← isAcyclicBelow_map_iff e.injective, ← PreCx.toCx_map (K.map e),
    isAcyclicBelow_map_iff (Function.Embedding.subtype _).injective]
  refine isAcyclicBelow_int_of_realization _ ?_
  exact (IsConnBelow.homeomorph_iff ((Nerve.relabelHomeomorph K e.toEmbedding).trans
    (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top _)).symm) m).1 h

end Connectivity

end TopComb
