module

public import TopComb.ManyNeighborly.Pattern
public import TopComb.FaceNumbers.Cyclic
public import TopComb.Polytope.EvenBlocks
public import TopComb.Polytope.BoundarySphere

/-!
# The cyclic sphere with one distinguished vertex

In `C(2k,n+2)` use the last point as the distinguished vertex. Its deletion
has a path of labels from zero to `n`. Its facets are the unions of `k`
disjoint dominoes along this path.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TopComb.Polytope TopComb.FaceNumbers

namespace TopComb.ManyNeighborly

variable {n k : ℕ} {X T : Finset ℕ}

/-- A triangulated sphere on exactly `N` labels with the prescribed neighborliness. -/
structure Sphere (d k N : ℕ) (K : PreAbstractSimplicialComplex ℕ) : Prop where
  sphere : K.IsCombinatorialSphere (d - 1)
  ground : ∀ T ∈ K, T ⊆ range N
  neighbor : ∀ T : Finset ℕ, T ⊆ range N → T.Nonempty → T.card ≤ k → T ∈ K

/-- Increasing parameters for the moment curve. -/
def moment (n : ℕ) (i : Fin (n+1+1)) : ℝ := i.val

private theorem moment_strict : StrictMono (moment n) := by
  intro i j hij
  exact Nat.cast_lt.mpr hij

/-- The boundary of the cyclic polytope as a precomplex. -/
def cyclic (n k : ℕ) : PreAbstractSimplicialComplex (Fin (n+1+1)) where
  faces := (boundaryCx (cyclicPts (2*k) (moment n))).faces
  isRelLowerSet_faces := fun {_} h =>
    ⟨(boundaryCx _).nonempty_of_mem _ h, fun _ hs hn =>
      (boundaryCx _).down_closed _ h _ hs hn⟩

private theorem cyclic_sphere (hk : 0 < k) (hn : 2*k ≤ n) :
    (cyclic n k).IsCombinatorialSphere (2*k-1) := by
  classical
  let f := cyclicPts (2*k) (moment n)
  have ht : StrictMono (moment n) := moment_strict
  have hi : Function.Injective f := injective_cyclicPts ht (by omega)
  have he : ∀ v, f v ∈ (hull f).extremePoints ℝ := by
    intro v
    unfold f
    rw [extremePoints_hull_cyclicPts ht (by omega) (by omega)]
    exact Set.mem_range_self v
  have hb := bijOn_image_boundaryCx hi he
    (interior_hull_cyclicPts_nonempty ht.injective (by omega : 2*k ≤ n+1))
  apply IsCombinatorialSphere.of_map hi
  have eq : (cyclic n k).map f = boundaryComplex (hull f) := by
    rw [← SetLike.coe_set_eq]
    exact hb.image_eq
  rw [eq]
  exact isCombinatorialSphere_boundaryComplex (isPolytope_hull _)
    (isSimplicial_hull_cyclicPts ht) (by omega) (finrank_vectorSpan_hull_cyclicPts ht (by omega))

/-- The cyclic sphere on the natural number labels. -/
def circle (n k : ℕ) := (cyclic n k).map Fin.val

private theorem lift_set (h : T ⊆ range (n+2)) :
    ∃ V : Finset (Fin (n+1+1)), V.image Fin.val = T := by
  have he : T ⊆ (univ : Finset (Fin (n+1+1))).image Fin.val := by
    intro i hi
    exact mem_image.mpr ⟨⟨i,mem_range.mp (h hi)⟩,mem_univ _,rfl⟩
  obtain ⟨V,_,hV⟩ := subset_image_iff.mp he
  exact ⟨V,hV⟩

theorem circle_sphere (hk : 0 < k) (hn : 2*k ≤ n) : Sphere (2*k) k (n+2) (circle n k) := by
  refine ⟨(cyclic_sphere hk hn).map _ Fin.val_injective, ?_, ?_⟩
  · intro T ht
    obtain ⟨V,_,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp ht
    exact image_subset_iff.mpr fun i _ => mem_range.mpr i.isLt
  intro T ht hne hc
  obtain ⟨V,rfl⟩ := lift_set ht
  have hn' := image_nonempty.mp hne
  rw [card_image_of_injective _ Fin.val_injective] at hc
  apply (image_mem_map_iff Fin.val_injective).mpr
  exact (isNeighborly_cyclicPts (moment_strict (n := n)) (by omega) V hn' hc).mem_boundaryCx hn'

private theorem stable_equiv {V : Finset (Fin (n+1+1))} :
    IsStable 2 V ↔ Spaced (V.image Fin.val) ∧
      (0 ∈ V.image Fin.val → n+1 ∉ V.image Fin.val) := by
  rw [isStable_two_iff (by omega)]
  constructor
  · intro h
    constructor
    · intro v hv hv'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      obtain ⟨j,hj,he⟩ := mem_image.mp hv'
      have hij : i + 1 = j := by
        apply Fin.ext
        rw [Fin.val_add_one, ite_eq_right]
        · exact he.symm
        intro he'
        have := congrArg Fin.val he'
        rw [Fin.val_last] at this
        omega
      exact h i hi (hij.symm ▸ hj)
    · intro h₀ hn
      obtain ⟨i,hi,he⟩ := mem_image.mp hn
      obtain ⟨j,hj,hj0⟩ := mem_image.mp h₀
      have hil : i = Fin.last _ := Fin.ext he
      have hij : i + 1 = j := by
        apply Fin.ext
        rw [Fin.val_add_one, ite_eq_left hil, hj0]
      exact h i hi (hij.symm ▸ hj)
  · rintro ⟨hs,hc⟩ i hi hi'
    have h₁ := mem_image_of_mem Fin.val hi
    have h₂ := mem_image_of_mem Fin.val hi'
    rw [Fin.val_add_one] at h₂
    split at h₂
    · rename_i he
      rw [he, Fin.val_last] at h₁
      exact hc h₂ h₁
    · exact hs i.val h₁ h₂

/-- Stable-subset test for faces in the cyclic sphere. -/
theorem circle_iff (hk : 0 < k) (hn : 2*k ≤ n) (hr : T ⊆ range (n+2))
    (hc : T.card < n+2) :
    T ∈ circle n k ↔ T.Nonempty ∧ ∀ Y ⊆ T, Spaced Y → (0 ∈ Y → n+1 ∉ Y) → Y.card ≤ k := by
  obtain ⟨V,rfl⟩ := lift_set hr
  rw [circle, image_mem_map_iff Fin.val_injective]
  have hnu : V ≠ univ := by
    rw [card_image_of_injective _ Fin.val_injective] at hc
    rintro rfl
    rw [card_univ, Fintype.card_fin] at hc
    omega
  change V ∈ (boundaryCx (cyclicPts (2*k) (moment n))).faces ↔ _
  rw [mem_boundaryCx_cyclicPts_iff_stable moment_strict hk (by omega), image_nonempty,
    and_iff_right hnu]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h Y hy hs he
    obtain ⟨U,hu,rfl⟩ := subset_image_iff.mp hy
    rw [card_image_of_injective _ Fin.val_injective]
    exact h U hu (stable_equiv.mpr ⟨hs,he⟩)
  · intro h U hu hs
    have ha := h (U.image Fin.val) (image_mono _ hu)
      (stable_equiv.mp hs).1 (stable_equiv.mp hs).2
    rwa [card_image_of_injective _ Fin.val_injective] at ha

/-- A missing face containing the distinguished vertex in the cyclic sphere. -/
theorem circle_missing (hk : 0 < k) (hn : 2*k ≤ n) (hx : Tag n k X) :
    insert (n+1) (up X) ∉ circle n k := by
  intro h
  have hc : (insert (n+1) (up X)).card = k+1 := by
    rw [card_insert_of_notMem hx.no_mid, card_up, hx.card]
  have hs : Spaced (insert (n+1) (up X)) := by
    intro i hi hi'
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hi' with he|he
    · omega
    · have := hx.middle _ he
      omega
    · have := hx.middle _ hi
      omega
    · exact hx.spaced.shift i hi he
  have ht := (circle_iff hk hn ((circle_sphere hk hn).ground _ h) (by omega)).mp h
  have := ht.2 _ (Subset.refl _) hs (by simp)
  omega

/-- Domino description of all facets missing the distinguished vertex. -/
theorem circle_away (hk : 0 < k) (hn : 2*k ≤ n) (hc : T.card = 2*k) (hp : n+1 ∉ T) :
    T ∈ circle n k ↔ ∃ X, Tag (n+1) k X ∧ T = tile X := by
  constructor
  · intro ht
    have hr := (circle_sphere hk hn).ground _ ht
    have hs := (circle_iff hk hn hr (by omega)).mp ht
    have ht' : T ⊆ range (n+1) := by
      intro i hi
      have := mem_range.mp (hr hi)
      have := ne_of_mem_of_not_mem hi hp
      exact mem_range.mpr (by omega)
    obtain ⟨X,hc',hb,hs',he⟩ := exists_dominoes ht' (d := k)
      (fun U hu hU => hs.2 U hu hU (fun _ hm => hp (hu hm))) (by omega)
    exact ⟨X,⟨hc',hs',hb⟩,eq_of_subset_of_card_le he
      (by rw [Spaced.card_tile hs', hc', hc])⟩
  · rintro ⟨X,hx,rfl⟩
    have hr : tile X ⊆ range (n+2) := by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact mem_range.mpr (Nat.lt_succ_of_le (hx.hi i hi))
      · exact mem_range.mpr ((hx.middle i hi).2.trans (Nat.lt_succ_self _))
    exact (circle_iff hk hn hr (by omega)).mpr ⟨card_pos.mp (by omega),
      fun U hu hs _ => (hs.card_le hu).trans_eq hx.card⟩

end TopComb.ManyNeighborly
