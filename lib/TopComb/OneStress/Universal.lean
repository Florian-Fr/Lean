module

public import TopComb.OneStress.Support

/-!
# Universal vertices

The sum of the second g-numbers of the vertex links is at least
the dimension. Each positive summand is one and comes from a vertex
joined to all other vertices.
-/

@[expose] public section

noncomputable section

open TopComb.FaceRing TopComb.GTheorem TopComb.GNumbers TopComb.TriangulatedSurfaces
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex Finset Module
open scoped Classical

namespace TopComb.OneStress

variable {ι k : Type*} [Field k] [CharP k 2] [DecidableEq ι] [Fintype ι]
  {K L : PreAbstractSimplicialComplex ι} {n : ℕ}

/-- The vertices of a complex on a finite ground set. -/
def verts (K : PreAbstractSimplicialComplex ι) : Finset ι :=
  (Rigidity.finite_vertices (K := K) (Set.toFinite _)).toFinset

omit [DecidableEq ι] in
@[simp] theorem vertex {v : ι} : v ∈ verts K ↔ {v} ∈ K :=
  Set.Finite.mem_toFinset _

omit [DecidableEq ι] in
theorem vert_count : (verts K).card = K.faceCount 0 := by
  exact Rigidity.card_toFinset_vertices (Set.toFinite _)

/-- Every member is joined to every vertex of the complex. -/
def Universal (K : PreAbstractSimplicialComplex ι) (x : ι) :=
  ∀ y ∈ verts K, {y, x} ∈ K

theorem pointwise {v : ι} (hv : v ∈ verts K) :
    (K.link {v}).faceCount 0 + 1 ≤ (verts K).card := by
  rw [← vert_count]
  have hs : verts (K.link {v}) ⊆ (verts K).erase v := by
    intro u hu
    obtain ⟨hu', hd, _⟩ := mem_link.mp (vertex.mp hu)
    exact mem_erase.mpr ⟨by simpa using hd, vertex.mpr hu'⟩
  have h := card_le_card hs
  rw [card_erase_of_mem hv] at h
  have := card_pos.mpr ⟨_, hv⟩
  omega

namespace Prime

variable (H : Prime k K n)
include H

theorem link_rank (v : ι) (hv : v ∈ verts K) :
    (finrank (GenericField k ι (n+1)) (stressPiece k (K.closedStar {v}) n 2) : ℤ) =
      gNumber (K.link {v}) n 2 := by
  have hn := H.dim
  have hl := H.sphere.link (vertex.mp hv) (by simp; omega)
  rw [card_singleton] at hl
  rw [finrank_stressPiece_closedStar (vertex.mp hv) (by simp; omega), card_singleton,
    finrank_stressPiece hl.isGorensteinStar (by omega), Nat.sub_add_cancel (by omega)]

theorem link_bound (v : ι) (hv : v ∈ verts K) :
    gNumber (K.link {v}) n 2 ≤ if Universal K v then (1 : ℤ) else 0 := by
  rw [← H.link_rank v hv]
  have h : K.closedStar {v} ≤ K := closedStar_le
  split
  · have h' := finrank_stressPiece_le_of_le (k := k) (d := n) h 2
    rw [H.rank] at h'
    exact_mod_cast h'
  · next he =>
      by_contra! hp
      exact he fun y hy => by
        have h₁ := H.spanning h (by exact_mod_cast hp) (vertex.mp hy)
        simpa using (mem_closedStar.mp h₁).2

theorem third : 0 ≤ gNumber K (n+1) 3 := by
  have hn := H.dim
  by_cases hn' : n = 4
  · subst n
    exact (gNumber_succ_eq_zero (k := 2) H.sphere.isGorensteinStar).symm.le
  rw [← finrank_stressPiece H.sphere.isGorensteinStar (by omega : 2 * 3 ≤ n+1)]
  positivity

/-- A set of `n` universal vertices on the `n`-sphere. -/
theorem universal_set :
    ∃ U ⊆ verts K, U.card = n ∧ ∀ x ∈ U, Universal K x := by
  have hsum := sum_gNumber_link (K := K) (Set.toFinite _) n 2
  rw [H.one] at hsum
  have hu := sum_le_sum H.link_bound
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hu
  have hh : n ≤ ((verts K).filter (Universal K)).card := by
    apply Nat.cast_le (α := ℤ) |>.mp
    apply le_trans _ hu
    unfold verts
    rw [hsum]
    norm_num
    linarith [H.third]
  obtain ⟨U, hs, hu⟩ := Finset.exists_subset_card_eq hh
  exact ⟨U, hs.trans (filter_subset _ _), hu, fun x hx => (mem_filter.mp (hs hx)).2⟩

end Prime

end TopComb.OneStress
