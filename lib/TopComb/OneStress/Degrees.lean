module

public import TopComb.OneStress.Universal

/-!
# Degrees off a universal set

The absence of missing facets forces degree at least n + 2.
With n universal vertices, the degree sum is exactly the sum of
the lower bounds at the remaining vertices plus the universal degrees.
-/

@[expose] public section

noncomputable section

open TopComb.FaceRing TopComb.GTheorem TopComb.GNumbers TopComb.TriangulatedSurfaces
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex Finset Module
open scoped Classical

namespace TopComb.OneStress

variable {ι k : Type*} [Field k] [CharP k 2] [DecidableEq ι] [Fintype ι]
  {K L : PreAbstractSimplicialComplex ι} {n : ℕ}

variable {U : Finset ι} {v x : ι}

/-- A set of n universal vertices. -/
structure Core (K : PreAbstractSimplicialComplex ι) (n : ℕ) (U : Finset ι) : Prop where
  sub : U ⊆ verts K
  size : U.card = n
  joined : ∀ v ∈ U, Universal K v

/-- The vertices off the core. -/
def rest (K : PreAbstractSimplicialComplex ι) (U : Finset ι) := verts K \ U

theorem at_link : x ∈ verts (K.link {v}) ↔ x ∈ verts K ∧ x ≠ v ∧ {x,v} ∈ K := by
  simp [mem_link]

theorem universal_degree (hv : v ∈ verts K) (h : Universal K v) :
    (K.link {v}).faceCount 0 = (verts K).card - 1 := by
  have he : verts (K.link {v}) = (verts K).erase v := by
    ext x
    rw [at_link, mem_erase]
    exact ⟨fun ⟨a,b,_⟩ => ⟨b,a⟩, fun ⟨b,a⟩ => ⟨a,b,h x a⟩⟩
  rw [← vert_count, he, card_erase_of_mem hv]

theorem twice_choose (n : ℕ) :
    (n + 2).choose 2 * 2 = (n+2) * (n+1) := by
  simpa [Nat.choose_one_right] using (Nat.add_one_mul_choose_eq (n+1) 1).symm

namespace Prime

variable (H : Prime k K n)
include H

theorem degree_lower (v : ι) (hv : v ∈ verts K) : n+2 ≤ (K.link {v}).faceCount 0 := by
  have hn := H.dim
  have hl := H.sphere.link (vertex.mp hv) (by simp; omega)
  rw [card_singleton] at hl
  have hp := hl.one_le_gNumber (i := 1) (by omega) (by omega)
  rw [gNumber, hNumber_one (by omega), hNumber_zero] at hp
  omega

theorem vertex_lower : n+3 ≤ (verts K).card := by
  obtain ⟨U, hU, he, _⟩ := H.universal_set
  have hn := H.dim
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < U.card by omega)
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (H.degree_lower v (hU hv))
    (pointwise (hU hv)))

theorem total :
    2 * K.faceCount 1 = ((verts K).card - n) * (n + 2) + n * ((verts K).card - 1) := by
  have hn := H.dim
  have hn' := H.vertex_lower
  have h := H.one
  rw [gNumber_two K (by omega : 1 ≤ n), ← vert_count] at h
  have hc := twice_choose n
  zify at hc
  zify [show n ≤ (verts K).card by omega, show 1 ≤ (verts K).card by omega]
  linarith

theorem degree (hu : Core K n U) (v : ι) (hv : v ∈ rest K U) :
    (K.link {v}).faceCount 0 = n + 2 := by
  have hs := Rigidity.sum_faceCount_link (K := K) (Set.toFinite _) 0
  change ∑ x ∈ verts K, (K.link {x}).faceCount 0 = 2 * K.faceCount 1 at hs
  rw [← sum_sdiff hu.sub, H.total, sum_congr (s₁ := U) rfl
    (fun x hx => universal_degree (hu.sub hx) (hu.joined x hx)), sum_const,
    smul_eq_mul, hu.size, Nat.add_right_cancel_iff] at hs
  symm
  refine (sum_eq_sum_iff_of_le (s := rest K U)
    (fun x hx => H.degree_lower x (mem_sdiff.mp hx).1)).mp ?_ v hv
  rw [sum_const, smul_eq_mul, rest, card_sdiff_of_subset hu.sub, hu.size]
  exact hs.symm

theorem two_neighbors (hu : Core K n U) (hv : v ∈ rest K U) :
    ((verts (K.link {v})) \ U).card = 2 := by
  have hh : U ⊆ verts (K.link {v}) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    rw [at_link, pair_comm]
    exact ⟨hu.sub hx, ne_of_mem_of_not_mem hx b, hu.joined x hx v a⟩
  rw [card_sdiff_of_subset hh, vert_count, H.degree hu v hv, hu.size]
  omega

end Prime

end TopComb.OneStress
