module

public import TopComb.Evasive.FourFifths.MarkedEulerBase
public import TopComb.Evasive.FourFifths.MarkedRelabel

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Weighted := List (Fin 544 × ℤ)

def intVal (w : Fin 544 → Bool) (i : Fin 544) : ℤ := if w i then 1 else 0

def indexedSum (w : Fin 544 → Bool) (l : Weighted) : ℤ :=
  (l.map fun t => t.2 * intVal w t.1).sum

def weightedCoeff (l : Weighted) (i : Fin 544) : ℤ :=
  (l.map fun t => if t.1 = i then t.2 else 0).sum

def coeffArray : Weighted → Array ℤ
  | [] => Array.replicate 544 0
  | (i,c) :: l => (coeffArray l).modify i.val (fun x => c+x)

@[simp] theorem coeffArray_size (l : Weighted) : (coeffArray l).size = 544 := by
  induction l with
  | nil => simp [coeffArray]
  | cons t l ih => rcases t with ⟨i,c⟩; simp [coeffArray, ih]

theorem coeffArray_get (l : Weighted) (i : Fin 544) :
    (coeffArray l)[i.val]'(by simp [i.isLt]) = weightedCoeff l i := by
  induction l with
  | nil => simp [coeffArray, weightedCoeff]
  | cons t l ih =>
    rcases t with ⟨j,c⟩
    simp only [coeffArray, Array.getElem_modify, weightedCoeff, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases hj : j = i
    · subst j; simp
    · have hne : j.val ≠ i.val := fun hh => hj (Fin.ext hh)
      simp [hj, hne]

theorem indexedSum_coeff (w : Fin 544 → Bool) (l : Weighted) :
    indexedSum w l = ∑ i : Fin 544, weightedCoeff l i * intVal w i := by
  induction l with
  | nil => simp [indexedSum, weightedCoeff]
  | cons t l ih =>
    rcases t with ⟨j,c⟩
    simp only [indexedSum, weightedCoeff, List.map_cons, List.sum_cons, add_mul,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    simp_rw [ite_mul, zero_mul]
    simp [Finset.sum_ite_eq]

theorem indexedSum_eq_of_coeffArray (w : Fin 544 → Bool) (l m : Weighted)
    (h : coeffArray l = coeffArray m) : indexedSum w l = indexedSum w m := by
  rw [indexedSum_coeff, indexedSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← coeffArray_get, ← coeffArray_get]
  have hh := congrArg (fun a : Array ℤ => a[i.val]?) h
  simp only [Array.getElem?_eq_getElem (by simp [i.isLt] : i.val < (coeffArray l).size),
    Array.getElem?_eq_getElem (by simp [i.isLt] : i.val < (coeffArray m).size),
    Option.some.injEq] at hh
  exact hh

structure SignedRel where
  rel : RelCert
  c : ℤ

structure EulerCert where
  x : ℕ
  p : Fin 120
  orbits : List ℕ
  rels : List SignedRel
  equation : Weighted

def EulerCert.raw (d : EulerCert) : Weighted := d.rels.map (fun t => (t.rel.i,t.c))

def OrbitListValid (e : Equiv.Perm (Fin 5)) (l : List ℕ) : Prop :=
  (∀ g ∈ l, (graph g).Nonempty) ∧
  (l.map graph).toFinset.biUnion id = Finset.univ ∧
  (∀ g ∈ l, ∀ h ∈ l, graph g ≠ graph h → Disjoint (graph g) (graph h)) ∧
  (∀ g ∈ l, (graph g).map (TopComb.potentialEdgeEquiv e).toEmbedding = graph g) ∧
  (∀ g ∈ l, ∀ a : Fin 10, edgeOf a ∈ graph g → ∀ b : Fin 10, edgeOf b ∈ graph g →
    ∃ k : Fin 10, TopComb.potentialEdgeEquiv (e ^ k.val) (edgeOf a) = edgeOf b)

noncomputable instance (e : Equiv.Perm (Fin 5)) (l : List ℕ) : Decidable (OrbitListValid e l) := by
  unfold OrbitListValid
  infer_instance

theorem orbitPermBdd_of_list {e : Equiv.Perm (Fin 5)} {l : List ℕ}
    (h : OrbitListValid e l) : orbitPermBdd e (l.map graph).toFinset := by
  rcases h with ⟨h1,h2,h3,h4,h5⟩
  refine ⟨?_,h2,?_,?_,?_⟩
  · intro A hA
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
    exact h1 g hg
  · intro A hA B hB hAB
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
    exact h3 g hg b hb hAB
  · intro A hA
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
    exact h4 g hg
  · intro A hA a ha b hb
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
    obtain ⟨i,rfl⟩ := edgeEquiv.surjective a
    obtain ⟨j,rfl⟩ := edgeEquiv.surjective b
    exact h5 g hg i ha j hb

def EulerGeometryValid (d : EulerCert) : Prop :=
  (marks d.x).Nonempty ∧ marks d.x ≠ Finset.univ ∧
  (marks d.x).map (permAt d.p).toEmbedding = marks d.x ∧
  OrbitListValid (permAt d.p) d.orbits ∧
  (d.orbits.map graph).Nodup

noncomputable instance (d : EulerCert) : Decidable (EulerGeometryValid d) := by
  unfold EulerGeometryValid
  infer_instance

def EulerTermsValid (d : EulerCert) : Prop :=
  d.rels.map (fun t => (t.rel.g,t.c)) = signedTerms d.orbits ∧
  (∀ t ∈ d.rels, t.rel.x = d.x ∧ RelValid t.rel) ∧
  coeffArray d.raw = coeffArray d.equation

noncomputable instance (d : EulerCert) : Decidable (EulerTermsValid d) := by
  unfold EulerTermsValid
  infer_instance

theorem EulerCert.sound {v : Value} (h : MarkedAxioms v) {d : EulerCert}
    (hg : EulerGeometryValid d) (ht : EulerTermsValid d) :
    indexedSum (assignment v) d.equation = 0 := by
  rcases hg with ⟨hX,hXp,hpres,horb,hn⟩
  rcases ht with ⟨hterms,hrels,hcoeff⟩
  rw [← indexedSum_eq_of_coeffArray _ _ _ hcoeff]
  have he := euler_from_orbits h d.x (permAt d.p) d.orbits hX hXp hpres (orbitPerm_of_bdd (orbitPermBdd_of_list horb)) hn
  rw [← hterms] at he
  simp only [termSum, List.map_map, Function.comp_def] at he
  unfold indexedSum EulerCert.raw intVal
  simp only [List.map_map, Function.comp_def]
  convert he using 2
  apply List.map_congr_left
  intro t ht
  have hrel := hrels t ht
  have hh := RelValid.sound h hrel.2
  rw [hrel.1] at hh
  rw [hh]

end TopComb.Evasive.FiveBlocks
