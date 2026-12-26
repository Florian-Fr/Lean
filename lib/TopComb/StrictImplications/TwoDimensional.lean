module

public import TopComb.ComplexClasses.ConnectedLinks
public import TopComb.ConstructibleComplexes.Wedges
import TopComb.Connectivity.NerveConn
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Complexes of dimension two

* `TopComb.StrictImplications.isCohenMacaulay_of_link_singleton`,
  `TopComb.StrictImplications.isHomotopyCohenMacaulay_of_link_singleton`: a complex of dimension at
  most two is Cohen–Macaulay if its reduced homology vanishes in the degrees at most one and the
  links of its vertices are connected, and similarly for homotopy Cohen–Macaulay complexes.
* `TopComb.StrictImplications.eulerChar_sup_add_inf`: the Euler characteristic of a union.
* `TopComb.StrictImplications.exists_unique_edge`: a one-dimensional pure complex with reduced
  Euler characteristic zero has at least two vertices that lie in only one edge.
* `TopComb.StrictImplications.not_isConstructible_of_link_deletion`: **let `K` be a complex of
  dimension two with reduced Euler characteristic zero that is not a simplex. If for all vertices
  with at most one exception the link has no cut vertex, then `K` is not constructible.** If `K` is
  constructed as `Y ∪ Z`, then the reduced Euler characteristic of the graph `Y ∩ Z` is zero. So
  this graph has at least two vertices with only one neighbour. If `v` is one of them and `w` its
  neighbour, then `w` is a cut vertex of the link of `v` in `K`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopologicalSpace

namespace TopComb.StrictImplications

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι}

/-! ### Cohen–Macaulay complexes of dimension two -/

section CohenMacaulay

variable [DecidableEq ι]

/-- A complex is path-connected if it has a vertex and any two vertices are joined by a path of
edges. -/
theorem isConnBelow_one_poly (h : ∃ v, {v} ∈ K)
    (h' : ∀ v w, {v} ∈ K → {w} ∈ K →
      Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) v w) :
    IsConnBelow 1 (Nerve.Poly K) := by
  have := ComplexClasses.connectedSpace_poly_iff.2 ⟨h, h'⟩
  rw [isConnBelow_one_iff]
  let e := PreCx.polyHomeomorph (⊤ : AbstractSimplicialComplex ι)
    (PreAbstractSimplicialComplex.le_top K)
  have h₁ : ConnectedSpace (PreCx.toCx K).Realization :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have h₂ : PathConnectedSpace (PreCx.toCx K).Realization :=
    pathConnectedSpace_iff_connectedSpace.2 h₁
  exact ⟨inferInstance, e.surjective.pathConnectedSpace e.continuous⟩

/-- The faces of the link of a face `σ` have at most `n - |σ|` vertices. -/
theorem card_add_card_le_of_mem_link {n : ℕ} (hn : ∀ σ ∈ K, σ.card ≤ n) {σ τ : Finset ι}
    (hτ : τ ∈ link K σ) : τ.card + σ.card ≤ n := by
  obtain ⟨-, hdis, h⟩ := mem_link_nonempty.1 hτ
  rw [← card_union_of_disjoint hdis]
  exact hn _ h

/-- **Cohen–Macaulay complexes of dimension two.** Let the faces of `K` have at most three vertices.
If the reduced homology of `K` vanishes in the degrees at most one and that of the link of every
vertex vanishes in the degrees at most zero, then `K` is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_link_singleton {R : Type*} [CommRing R] (hcard : ∀ σ ∈ K, σ.card ≤ 3)
    (hK : IsAcyclicBelow R K 3) (h : ∀ v, {v} ∈ K → IsAcyclicBelow R (link K {v}) 2) :
    IsCohenMacaulay R K := by
  rintro σ hσ τ hτ
  have hle := card_add_card_le_of_mem_link hcard hτ
  obtain h₀ | h₁ | h₂ : σ.card = 0 ∨ σ.card = 1 ∨ 2 ≤ σ.card := by omega
  · rw [card_eq_zero.1 h₀, link_empty]
    exact hK.mono (by omega)
  · obtain ⟨v, rfl⟩ := card_eq_one.1 h₁
    exact (h v (hσ.resolve_left (singleton_ne_empty v))).mono (by omega)
  · exact (isAcyclicBelow_one_of_mem hτ).mono (by omega)

/-- **Homotopy Cohen–Macaulay complexes of dimension two.** Let the faces of `K` have at most three
vertices. If `K` is simply connected and the link of every vertex is path-connected, then `K` is
homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_of_link_singleton (hcard : ∀ σ ∈ K, σ.card ≤ 3)
    (hK : IsConnBelow 2 (Nerve.Poly K))
    (h : ∀ v, {v} ∈ K → IsConnBelow 1 (Nerve.Poly (link K {v}))) :
    IsHomotopyCohenMacaulay K := by
  rintro σ hσ τ hτ
  have hle := card_add_card_le_of_mem_link hcard hτ
  obtain h₀ | h₁ | h₂ : σ.card = 0 ∨ σ.card = 1 ∨ 2 ≤ σ.card := by omega
  · rw [card_eq_zero.1 h₀, link_empty]
    exact hK.mono (by omega)
  · obtain ⟨v, rfl⟩ := card_eq_one.1 h₁
    exact (h v (hσ.resolve_left (singleton_ne_empty v))).mono (by omega)
  · rw [show τ.card - 1 = 0 by omega]
    exact ⟨NerveConn.nonempty_poly_of_mem hτ, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

end CohenMacaulay

/-! ### The Euler characteristic -/

/-- **The Euler characteristic of a union.** -/
theorem eulerChar_sup_add_inf (hK : K.faces.Finite) (hL : L.faces.Finite) :
    (K ⊔ L).eulerChar + (K ⊓ L).eulerChar = K.eulerChar + L.eulerChar := by
  classical
  have hsup : (K ⊔ L).faces.Finite := (hK.union hL).subset fun _ h => mem_sup.1 h
  have hinf : (K ⊓ L).faces.Finite := hK.subset fun _ h => (mem_inf.1 h).1
  have hunion : hK.toFinset ∪ hL.toFinset = hsup.toFinset := by
    ext τ
    rw [mem_union, hK.mem_toFinset, hL.mem_toFinset, hsup.mem_toFinset]
    exact mem_sup.symm
  have hinter : hK.toFinset ∩ hL.toFinset = hinf.toFinset := by
    ext τ
    rw [mem_inter, hK.mem_toFinset, hL.mem_toFinset, hinf.mem_toFinset]
    exact mem_inf.symm
  rw [eulerChar_eq_sum_toFinset hsup, eulerChar_eq_sum_toFinset hinf,
    eulerChar_eq_sum_toFinset hK, eulerChar_eq_sum_toFinset hL, ← hunion, ← hinter,
    sum_union_inter]

/-- **Two leaves.** In a finite one-dimensional pure complex with reduced Euler characteristic zero
there are at least two vertices that are contained in exactly one edge: there is one that is
different from a given vertex `u`. -/
theorem exists_unique_edge (hK : K.IsPure 1) (hfin : K.faces.Finite) (h : K.reducedEulerChar = 0)
    (u : ι) : ∃ v, v ≠ u ∧ {v} ∈ K ∧ ∃! e, e ∈ K ∧ e.card = 2 ∧ v ∈ e := by
  classical
  by_contra! hcon
  let E := hfin.toFinset.filter fun e => e.card = 2
  let V := hfin.toFinset.filter fun e => ¬ e.card = 2
  have hmem : ∀ s, s ∈ hfin.toFinset ↔ s ∈ K := fun s => hfin.mem_toFinset
  have hV₁ : ∀ s ∈ V, ∃ v, s = {v} := fun s hs => by
    obtain ⟨hs, hs2⟩ := mem_filter.1 hs
    have h₁ := hK.card_le ((hmem s).1 hs)
    have h₂ := card_pos.2 (K.isRelLowerSet_faces ((hmem s).1 hs)).1
    exact card_eq_one.1 (by omega)
  have hχ : K.eulerChar = V.card - E.card := by
    have h₁ : ∑ e ∈ E, (-1 : ℤ) ^ (e.card + 1) = ∑ _e ∈ E, (-1 : ℤ) :=
      sum_congr rfl fun e he => by rw [(mem_filter.1 he).2]; norm_num
    have h₂ : ∑ e ∈ V, (-1 : ℤ) ^ (e.card + 1) = ∑ _e ∈ V, (1 : ℤ) :=
      sum_congr rfl fun e he => by
        obtain ⟨v, rfl⟩ := hV₁ e he
        rw [card_singleton]
        norm_num
    rw [eulerChar_eq_sum_toFinset hfin,
      ← sum_filter_add_sum_filter_not hfin.toFinset (fun e => e.card = 2)]
    change ∑ e ∈ E, _ + ∑ e ∈ V, _ = _
    rw [h₁, h₂, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hdeg : ∀ s ∈ V, (if s = {u} then 1 else 2) ≤
      (bipartiteAbove (fun s t : Finset ι => s ⊆ t) E s).card := fun s hs => by
    obtain ⟨v, rfl⟩ := hV₁ s hs
    have hv := (hmem _).1 (mem_filter.1 hs).1
    obtain ⟨e, he, hve, hec⟩ := hK.exists_coface hv
    have hmem' : e ∈ bipartiteAbove (fun s t : Finset ι => s ⊆ t) E {v} :=
      mem_filter.2 ⟨mem_filter.2 ⟨(hmem _).2 he, hec⟩, hve⟩
    split_ifs with hvu
    · exact card_pos.2 ⟨e, hmem'⟩
    by_contra! hlt
    refine hcon v (fun e => hvu (e ▸ rfl)) hv
      ⟨e, ⟨he, hec, singleton_subset_iff.1 hve⟩, fun e' ⟨he', hec', hve'⟩ => ?_⟩
    exact card_le_one.1 (Nat.lt_succ_iff.1 hlt) _ (mem_filter.2
      ⟨mem_filter.2 ⟨(hmem _).2 he', hec'⟩, singleton_subset_iff.2 hve'⟩) _ hmem'
  have hdeg' : ∀ e ∈ E, (bipartiteBelow (fun s t : Finset ι => s ⊆ t) V e).card ≤ 2 := by
    intro e he
    obtain ⟨-, hec⟩ := mem_filter.1 he
    refine (card_le_card (t := e.image fun v => {v}) fun s hs => ?_).trans
      (card_image_le.trans hec.le)
    obtain ⟨hs, hse⟩ := mem_filter.1 hs
    obtain ⟨v, rfl⟩ := hV₁ s hs
    exact mem_image.2 ⟨v, singleton_subset_iff.1 hse, rfl⟩
  have h₁ := (sum_le_sum hdeg).trans ((sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := V) (t := E) fun s t : Finset ι => s ⊆ t).le.trans (sum_le_sum hdeg'))
  have h₂ : 2 * V.card ≤ ∑ s ∈ V, (if s = {u} then 1 else 2) + 1 := by
    have h₃ : ∑ s ∈ V, 2 ≤ ∑ s ∈ V, ((if s = {u} then 1 else 2) + if s = {u} then 1 else 0) :=
      sum_le_sum fun s _ => by split_ifs <;> omega
    have h₄ : ∑ s ∈ V, (if s = {u} then 1 else 0) ≤ 1 := by
      rw [sum_ite_eq']
      split_ifs <;> omega
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h₃
    omega
  rw [sum_const, smul_eq_mul] at h₁
  rw [reducedEulerChar_def, hχ] at h
  omega

/-! ### Complexes that are not constructible -/

variable [DecidableEq ι]

/-- **A criterion for complexes that are not constructible.** Let `K` be a complex of dimension two
with reduced Euler characteristic zero that is not a simplex. Suppose that the links of all vertices
`v`, with at most one exception `u`, have no cut vertex: if a vertex `w` is removed from the link of
`v`, any two of the remaining vertices are still joined by a path. Then `K` is not constructible. -/
theorem not_isConstructible_of_link_deletion (hne : ∀ V, K ≠ simplex V)
    (hχ : K.reducedEulerChar = 0) (u : ι)
    (h : ∀ v, v ≠ u → ∀ w a b, {a} ∈ deletion (link K {v}) {w} → {b} ∈ deletion (link K {v}) {w} →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset ι) ∈ deletion (link K {v}) {w}) a b) :
    ¬ IsConstructible K 3 := by
  intro hK
  generalize hn : 3 = n at hK
  cases hK with
  | simplex V => exact hne V rfl
  | @sup Y Z n hY hZ hW =>
  obtain rfl : n = 2 := by omega
  -- the graph `Y ⊓ Z` has reduced Euler characteristic zero
  have hYfin := hY.finite_faces
  have hZfin := hZ.finite_faces
  have hWχ : (Y ⊓ Z).reducedEulerChar = 0 := by
    have h₁ := hY.nonempty_homotopyEquiv_sphereBouquet.1
    have h₂ := hZ.nonempty_homotopyEquiv_sphereBouquet.1
    have h₃ := hW.nonempty_homotopyEquiv_sphereBouquet.1
    have h₄ := eulerChar_sup_add_inf hYfin hZfin
    rw [reducedEulerChar_def] at hχ h₁ h₂ h₃ ⊢
    omega
  -- so it has a vertex `v ≠ u` that lies in only one edge `{v, w}`
  obtain ⟨v, hvu, hv, e, ⟨he, hec, hve⟩, huniq⟩ :=
    exists_unique_edge hW.isPure hW.finite_faces hWχ u
  obtain ⟨w, hw⟩ := card_eq_one.1 (show (e.erase v).card = 1 by rw [card_erase_of_mem hve, hec])
  have hleaf : ∀ x, x ≠ v → ({x, v} : Finset ι) ∈ Y ⊓ Z → x = w := fun x hx hxv => by
    have := huniq _ ⟨hxv, card_pair hx, by simp⟩
    have hx' : x ∈ e.erase v := mem_erase.2 ⟨hx, this ▸ mem_insert_self _ _⟩
    exact mem_singleton.1 (hw ▸ hx')
  -- both links of `v` in `Y` and in `Z` have a vertex different from `w`
  have hex : ∀ {X : PreAbstractSimplicialComplex ι}, X.IsPure 2 → {v} ∈ X →
      ∃ a, a ≠ v ∧ a ≠ w ∧ ({a, v} : Finset ι) ∈ X := fun {X} hX hvX => by
    obtain ⟨t, ht, hvt, htc⟩ := hX.exists_coface hvX
    have hvt := singleton_subset_iff.1 hvt
    obtain ⟨a, ha⟩ : ((t.erase v).erase w).Nonempty := by
      refine card_pos.1 ?_
      have h₁ := pred_card_le_card_erase (s := t.erase v) (a := w)
      rw [card_erase_of_mem hvt, htc] at h₁
      omega
    rw [mem_erase, mem_erase] at ha
    exact ⟨a, ha.2.1, ha.1, (X.isRelLowerSet_faces ht).2
      (insert_subset ha.2.2 (singleton_subset_iff.2 hvt)) (insert_nonempty _ _)⟩
  obtain ⟨hvY, hvZ⟩ := mem_inf.1 hv
  obtain ⟨a, hav, haw, haY⟩ := hex hY.isPure hvY
  obtain ⟨b, hbv, hbw, hbZ⟩ := hex hZ.isPure hvZ
  have hD : ∀ s : Finset ι, s ∈ deletion (link (Y ⊔ Z) {v}) {w} ↔
      (s.Nonempty ∧ v ∉ s ∧ (s ∪ {v} ∈ Y ∨ s ∪ {v} ∈ Z)) ∧ w ∉ s := fun s => by
    rw [mem_deletion, mem_link_nonempty, mem_sup, disjoint_singleton_right, singleton_subset_iff]
  have hpath := h v hvu w a b
    ((hD _).2 ⟨⟨singleton_nonempty _, by simpa using hav.symm, .inl haY⟩, by simpa using haw.symm⟩)
    ((hD _).2 ⟨⟨singleton_nonempty _, by simpa using hbv.symm, .inr hbZ⟩, by simpa using hbw.symm⟩)
  -- a path that avoids `w` remains in the link of `v` in `Y`
  have key : ∀ x, Relation.ReflTransGen
      (fun x y => ({x, y} : Finset ι) ∈ deletion (link (Y ⊔ Z) {v}) {w}) a x →
        ({x, v} : Finset ι) ∈ Y := by
    intro x hx
    induction hx with
    | refl => exact haY
    | @tail x y _ hxy ih =>
      obtain ⟨⟨-, hvxy, hxy⟩, hwxy⟩ := (hD _).1 hxy
      rw [mem_insert, mem_singleton, not_or] at hvxy hwxy
      have hsub : ∀ z ∈ ({x, y} : Finset ι), ({z, v} : Finset ι) ⊆ {x, y} ∪ {v} := fun z hz =>
        union_subset_union (singleton_subset_iff.2 hz) (Subset.refl {v})
      rcases hxy with hxy | hxy
      · exact (Y.isRelLowerSet_faces hxy).2 (hsub y (by simp))
          (insert_nonempty _ _)
      · exact absurd (hleaf x (Ne.symm hvxy.1) (mem_inf.2 ⟨ih, (Z.isRelLowerSet_faces hxy).2
          (hsub x (by simp)) (insert_nonempty _ _)⟩))
          (Ne.symm hwxy.1)
  exact hbw (hleaf b hbv (mem_inf.2 ⟨key b hpath, hbZ⟩))

end TopComb.StrictImplications
