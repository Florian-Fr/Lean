module

public import TopComb.SphereIndependence.Basic
public import TopComb.StellarMoves.Preservation
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex

/-!
# Stellar subdivisions with independent centers

Subdivide faces no two of which belong to a common simplex. The centers form an
independent set. For edge subdivisions the flag condition is preserved. This is
the common step of Lemmas 3.2 and 4.2 of arXiv:2608.05568.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.Rigidity TopComb.FaceNumbers

namespace TopComb.SphereIndependence

variable {K : PreAbstractSimplicialComplex ℕ} {I E : Finset ℕ} {k d : ℕ}
  {A : Finset (Finset ℕ)} {flag : Bool}

/-- Faces with `k` vertices of which no two distinct members are in a common simplex. -/
structure Separated (K : PreAbstractSimplicialComplex ℕ) (A : Finset (Finset ℕ))
    (k : ℕ) : Prop where
  mem : ∀ a ∈ A, a ∈ K
  size : ∀ a ∈ A, #a = k
  apart : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a ∪ b ∉ K

/-- The labels in `E` are reserved for a disjoint complex. -/
def Avoids (K : PreAbstractSimplicialComplex ℕ) (E : Finset ℕ) : Prop :=
  ∀ v ∈ E, {v} ∉ K

theorem fresh (hK : K.faces.Finite) (E : Finset ℕ) : ∃ v, v ∉ E ∧ {v} ∉ K := by
  obtain ⟨v, hv⟩ := (E.finite_toSet.union (Rigidity.finite_vertices hK)).exists_notMem
  exact ⟨v, fun h => hv (.inl h), fun h => hv (.inr h)⟩

theorem Avoids.stellar (h : Avoids K E) {v : ℕ} (hv : v ∉ E) (a : Finset ℕ) :
    Avoids (stellarSubdivision K a v) E := by
  intro x hx h'
  rcases eq_or_singleton_mem_of_singleton_mem_stellarSubdivision h' with rfl | h'
  · exact hv hx
  exact h x hx h'

theorem vertices_stellar {a : Finset ℕ} (ha : a ∈ K) (hsize : 2 ≤ #a) (v : ℕ) :
    Rigidity.vertices (stellarSubdivision K a v) = insert v (Rigidity.vertices K) := by
  ext x
  refine ⟨fun h => eq_or_singleton_mem_of_singleton_mem_stellarSubdivision h, ?_⟩
  rintro (rfl | hx)
  · exact singleton_mem_stellarSubdivision_iff.2 ha
  by_cases he : v = x
  · subst v
    exact singleton_mem_stellarSubdivision_iff.2 ha
  exact (mem_stellarSubdivision_iff_of_notMem (mt mem_singleton.1 he)).2
    ⟨hx, fun h => by have := card_le_card h; simp at this; omega⟩

theorem count_stellar (hK : K.faces.Finite) {a : Finset ℕ} (ha : a ∈ K)
    (hsize : 2 ≤ #a) {v : ℕ} (hv : {v} ∉ K) :
    (stellarSubdivision K a v).faceCount 0 = K.faceCount 0 + 1 := by
  rw [← ncard_vertices, ← ncard_vertices, vertices_stellar ha hsize,
    Set.ncard_insert_of_notMem (s := Rigidity.vertices K) hv (Rigidity.finite_vertices hK)]

private theorem subdivide_aux (hs : K.IsCombinatorialSphere d) (hE : Avoids K E)
    (hA : Separated K A k) (hk : 2 ≤ k) (hf : flag = true → K.IsFlag)
    (hk' : flag = true → k = 2) (hi : Independent K I)
    (hsep : ∀ x ∈ I, ∀ a ∈ A, insert x a ∉ K) :
    ∃ L : PreAbstractSimplicialComplex ℕ, L.IsCombinatorialSphere d ∧ Avoids L E ∧
      (flag = true → L.IsFlag) ∧ L.faceCount 0 = K.faceCount 0 + #A ∧
      ∃ J, Independent L J ∧ #J = #I + #A := by
  induction A using Finset.induction_on generalizing K I with
  | empty => exact ⟨K, hs, hE, hf, by simp, I, hi, by simp⟩
  | @insert a A ha ih =>
    obtain ⟨v, hv, hvK⟩ := fresh hs.finite_faces E
    have ha' := mem_insert_self a A
    have hfa := hA.mem a ha'
    have hsize := hA.size a ha'
    have hvI : v ∉ I := fun h => hvK (hi.mem v h)
    have hout (s) (h : s ∈ K) : v ∉ s :=
      fun hv => hvK ((K.isRelLowerSet_faces h).2 (singleton_subset_iff.2 hv)
        (singleton_nonempty _))
    let L := stellarSubdivision K a v
    have hrest : Separated L A k := by
      refine ⟨fun b hb => ?_, fun b hb => hA.size b (mem_insert_of_mem hb),
        fun b hb c hc hbc h => ?_⟩
      · have hbK := hA.mem b (mem_insert_of_mem hb)
        refine (mem_stellarSubdivision_iff_of_notMem (hout b hbK)).2 ⟨hbK, fun hab => ?_⟩
        exact hA.apart a ha' b (mem_insert_of_mem hb)
          (fun e => ha (e ▸ hb)) (by rwa [union_eq_right.2 hab])
      have h1 := hout _ (hA.mem b (mem_insert_of_mem hb))
      have h2 := hout _ (hA.mem c (mem_insert_of_mem hc))
      exact hA.apart b (mem_insert_of_mem hb) c (mem_insert_of_mem hc) hbc
        ((mem_stellarSubdivision_iff_of_notMem (notMem_union.2 ⟨h1, h2⟩)).1 h).1
    have hpair (x) (hx : x ∈ I) : {v, x} ∉ L := by
      have hne : v ≠ x := fun he => hvI (he ▸ hx)
      intro he
      have h := ((insert_mem_stellarSubdivision_iff (mt mem_singleton.1 hne)).1 he).2
      exact hsep x hx a ha' (by simpa using h)
    have hi' : Independent L (insert v I) := by
      refine ⟨fun x hx => ?_, fun x hx y hy hxy h => ?_⟩
      · rw [← Rigidity.mem_vertices, vertices_stellar hfa (by omega)]
        exact (mem_insert.1 hx).imp id (hi.mem x)
      rcases mem_insert.1 hx with rfl | hxI
      · exact hpair y ((mem_insert.1 hy).resolve_left hxy.symm) h
      rcases mem_insert.1 hy with rfl | hyI
      · exact hpair x hxI (by rwa [pair_comm])
      have hnv : v ∉ ({x, y} : Finset ℕ) :=
        fun h => (mem_insert.1 h).elim (fun e => hvI (e ▸ hxI))
          (fun e => hvI (mem_singleton.1 e ▸ hyI))
      exact hi.nonedge x hxI y hyI hxy ((mem_stellarSubdivision_iff_of_notMem hnv).1 h).1
    have hsep' : ∀ x ∈ insert v I, ∀ b ∈ A, insert x b ∉ L := by
      intro x hx b hb he
      have hvb := hout b (hA.mem b (mem_insert_of_mem hb))
      rcases mem_insert.1 hx with rfl | hx
      · exact hA.apart b (mem_insert_of_mem hb) a ha' (fun e => ha (e ▸ hb))
          ((insert_mem_stellarSubdivision_iff hvb).1 he).2
      have hvx : v ∉ insert x b := fun h =>
        (mem_insert.1 h).elim (fun e => hvI (e ▸ hx)) hvb
      exact hsep x hx b (mem_insert_of_mem hb)
        ((mem_stellarSubdivision_iff_of_notMem hvx).1 he).1
    have hf' : flag = true → L.IsFlag := by
      intro ht
      obtain ⟨x, y, _, he⟩ := card_eq_two.1 (hsize.trans (hk' ht))
      subst a
      exact StellarMoves.isFlag_stellarSubdivision_pair (hf ht) hfa hvK
    obtain ⟨M, hM, hME, hMf, hn, J, hJ, hj⟩ := ih (hs.stellarSubdivision hfa hvK)
      (hE.stellar hv a) hrest hf' hi' hsep'
    rw [count_stellar hs.finite_faces hfa (by omega) hvK] at hn
    rw [card_insert_of_notMem hvI] at hj
    rw [card_insert_of_notMem ha]
    exact ⟨M, hM, hME, hMf, by omega, J, hJ, by omega⟩

/-- **Independent centers**, the construction used in Lemmas 3.2 and 4.2 of
arXiv:2608.05568. Any prescribed number of the faces may be subdivided. -/
theorem Separated.subdivide (hA : Separated K A k) (hs : K.IsCombinatorialSphere d)
    (hE : Avoids K E) (hk : 2 ≤ k) (hf : flag = true → K.IsFlag)
    (hk' : flag = true → k = 2) {r : ℕ} (hr : r ≤ #A) :
    ∃ L : PreAbstractSimplicialComplex ℕ, L.IsCombinatorialSphere d ∧ Avoids L E ∧
      (flag = true → L.IsFlag) ∧ L.faceCount 0 = K.faceCount 0 + r ∧
      ∃ J, Independent L J ∧ #J = r := by
  obtain ⟨F, hF, hcard⟩ := exists_subset_card_eq hr
  have h : Separated K F k := ⟨fun a ha => hA.mem a (hF ha), fun a ha => hA.size a (hF ha),
    fun a ha b hb => hA.apart a (hF ha) b (hF hb)⟩
  simpa [hcard] using subdivide_aux (I := ∅) hs hE h hk hf hk'
    ⟨by simp, by simp⟩ (by simp)

end TopComb.SphereIndependence
