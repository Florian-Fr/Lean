module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.AlternatingIncidence
public import TopComb.Morse.Incidence
public import TopComb.Morse.SimplicialRealization

@[expose] public section

/-!
# Discrete Morse theory: incidence numbers for simplicial complexes

Let `K` be a finite simplicial complex with ordered vertices and `M` an acyclic matching on its
nonempty faces. The incidence numbers of the cells of the realization of `K` are the simplicial
incidence numbers `(-1)ⁱ` for the deletion of the vertex in position `i`, multiplied by a unit that
depends only on the dimension. So the incidence numbers of the CW complex of the critical faces are
given by integral sums over alternating paths, in which all weights are `1` or `-1`.

## Main definitions and results

* `TopComb.simplexIncidence`: the incidence number of two simplices, given by their vertex sets.
* `TopComb.incidence_ofFace`: the comparison with the cellular incidence numbers.
* `TopComb.PosetMatching.finsum_pathWeight_comap_symm`: sums over alternating paths are preserved by
  isomorphisms of posets.
* `TopComb.PosetMatching.finsum_simplexIncidence_cast`: the path sums over any ring are the images
  of the integral ones.
* `TopComb.PosetMatching.IsAcyclic.exists_cwComplex_incidence_realization`: the main theorem.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 11.13, p. 189.
-/

noncomputable section

open Set Metric Topology Topology.RelCWComplex TauCeti TauCeti.SetLike
open AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

open CellPoset

universe u v w

/-! ### Alternating paths and isomorphisms of posets -/

namespace PosetMatching

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] (M : PosetMatching P) (e : P ≃o Q)

/-- The lower elements of a matching that is transported by an isomorphism of posets. -/
theorem mem_lower_comap_symm {a : P} :
    e a ∈ (M.comap e.symm.toOrderEmbedding).lower ↔ a ∈ M.lower := by
  have h : e.symm.toOrderEmbedding (e a) = a := e.symm_apply_apply a
  rw [mem_lower_comap, h]
  exact ⟨fun h => h.1, fun h => ⟨h, e (M.up a), e.symm_apply_apply _⟩⟩

/-- The partners in a matching that is transported by an isomorphism of posets. -/
theorem up_comap_symm {a : P} (ha : a ∈ M.lower) :
    (M.comap e.symm.toOrderEmbedding).up (e a) = e (M.up a) := by
  have h := apply_up_comap (M := M) (f := e.symm.toOrderEmbedding)
    ((M.mem_lower_comap_symm e).mpr ha)
  exact e.symm_apply_eq.mp (h.trans (congrArg M.up (e.symm_apply_apply a)))

/-- The critical elements of a matching that is transported by an isomorphism of posets. -/
theorem mem_critical_comap_symm {a : P} :
    e a ∈ (M.comap e.symm.toOrderEmbedding).critical ↔ a ∈ M.critical := by
  refine and_congr (not_congr (M.mem_lower_comap_symm e)) (not_congr ⟨?_, ?_⟩)
  · rintro ⟨b, hb, h⟩
    obtain ⟨b, rfl⟩ := e.surjective b
    have hb' := (M.mem_lower_comap_symm e).mp hb
    rw [M.up_comap_symm e hb'] at h
    exact ⟨b, hb', e.injective h⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨e b, (M.mem_lower_comap_symm e).mpr hb, M.up_comap_symm e hb⟩

variable {R : Type v} [CommRing R] (w : Q → Q → R)

/-- An isomorphism of posets carries alternating paths to alternating paths. -/
theorem isAlternatingPath_comap_symm (s t : P) (l : List P) :
    (M.comap e.symm.toOrderEmbedding).IsAlternatingPath w (e s) (l.map e) (e t) ↔
      M.IsAlternatingPath (fun x y => w (e x) (e y)) s l t := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, isAlternatingPath_cons, isAlternatingPath_cons, M.mem_lower_comap_symm e]
    refine and_congr_right fun ha => and_congr_right fun _ => and_congr ?_ ?_
    · rw [List.mem_map_of_injective e.injective]
    · rw [M.up_comap_symm e ha, ih]

/-- An isomorphism of posets preserves the weights of paths. -/
theorem pathWeight_comap_symm (s t : P) (l : List P) (hl : ∀ a ∈ l, a ∈ M.lower) :
    (M.comap e.symm.toOrderEmbedding).pathWeight w (e s) (l.map e) (e t) =
      M.pathWeight (fun x y => w (e x) (e y)) s l t := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, pathWeight_cons, pathWeight_cons, M.up_comap_symm e (hl a
      List.mem_cons_self), ih _ fun a ha => hl a (List.mem_cons_of_mem _ ha)]

/-- An isomorphism of posets preserves the sums over alternating paths. -/
theorem finsum_pathWeight_comap_symm (s t : P) :
    ∑ᶠ l ∈ {l | (M.comap e.symm.toOrderEmbedding).IsAlternatingPath w (e s) l (e t)},
        (M.comap e.symm.toOrderEmbedding).pathWeight w (e s) l (e t) =
      ∑ᶠ l ∈ {l | M.IsAlternatingPath (fun x y => w (e x) (e y)) s l t},
        M.pathWeight (fun x y => w (e x) (e y)) s l t := by
  refine (finsum_mem_eq_of_bijOn (List.map e) ⟨fun l hl => ?_, ?_, fun l hl => ?_⟩
    fun l hl => ?_).symm
  · exact (M.isAlternatingPath_comap_symm e w s t l).mpr hl
  · exact (List.map_injective_iff.mpr e.injective).injOn
  · obtain ⟨l, rfl⟩ := List.map_surjective_iff.mpr e.surjective l
    exact ⟨l, (M.isAlternatingPath_comap_symm e w s t l).mp hl, rfl⟩
  · exact (M.pathWeight_comap_symm e w s t l hl.1).symm

end PosetMatching

/-! ### Incidence numbers of simplices -/

section Simplex

variable {ι : Type u} [LinearOrder ι]

/-- The incidence number `[τ : σ]` of two simplices with ordered vertices, given by their vertex
sets. If `τ` is obtained from `σ` by the deletion of a vertex, then it is `(-1)ⁱ`, where `i` is the
number of vertices of `σ` before the deleted one; otherwise it is zero. -/
def simplexIncidence (τ σ : Finset ι) : ℤ :=
  ∑ v ∈ σ, if σ.erase v = τ then (-1) ^ (σ.filter (· < v)).card else 0

/-- The incidence number of a simplex and the simplex obtained by the deletion of one vertex. -/
theorem simplexIncidence_erase {σ : Finset ι} {v : ι} (hv : v ∈ σ) :
    simplexIncidence (σ.erase v) σ = (-1) ^ (σ.filter (· < v)).card := by
  rw [simplexIncidence, Finset.sum_eq_single_of_mem v hv, ite_eq_left rfl]
  exact fun w hw hwv => ite_eq_right fun h => hwv ((Finset.erase_inj σ hw).mp h)

/-- The incidence number of two simplices is not zero if and only if the first one is obtained from
the second one by the deletion of a vertex. -/
theorem simplexIncidence_ne_zero_iff {τ σ : Finset ι} :
    simplexIncidence τ σ ≠ 0 ↔ ∃ v ∈ σ, σ.erase v = τ := by
  constructor
  · intro h
    obtain ⟨v, hv, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨v, hv, (ite_ne_right_iff.mp h).1⟩
  · rintro ⟨v, hv, rfl⟩
    rw [simplexIncidence_erase hv]
    exact pow_ne_zero _ (by decide)

/-- The incidence number of a simplex and one of its facets has square one. -/
theorem simplexIncidence_mul_self {τ σ : Finset ι} (h : ∃ v ∈ σ, σ.erase v = τ) :
    simplexIncidence τ σ * simplexIncidence τ σ = 1 := by
  obtain ⟨v, hv, rfl⟩ := h
  rw [simplexIncidence_erase hv, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

/-- The vertex in position `j` of the increasing enumeration has `j` vertices before it. -/
theorem card_filter_lt_vertexEmbedding {K : AbstractSimplicialComplex ι} {n : ℕ}
    (c : RealizationCell K n) (j : Fin (n + 1)) :
    (c.1.1.filter (· < c.vertexEmbedding j)).card = j := by
  have h : c.1.1.filter (· < c.vertexEmbedding j) =
      (Finset.univ.filter (· < j)).map c.vertexEmbedding := by
    ext x
    rw [Finset.mem_filter, ← c.image_vertexEmbedding, Finset.mem_map]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, c.strictMono_vertexEmbedding.lt_iff_lt.mp h, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, rfl⟩, c.strictMono_vertexEmbedding h⟩
  rw [h, Finset.card_map]
  simp only [Fin.lt_def]
  rw [Fin.card_filter_val_lt]
  omega

variable (K : AbstractSimplicialComplex ι) (R : Type u) [CommRing R]

attribute [local instance] realizationCWComplex

/-- The cell of a face with `n + 1` vertices, as a cell of dimension `n`. -/
theorem ofFace_eq (σ : Face K.toPreAbstractSimplicialComplex) {n : ℕ} (h : σ.1.card = n + 1) :
    ofFace K σ = ⟨n, (realizationCellEquiv K n).symm ⟨σ, h⟩⟩ := by
  obtain rfl : n = σ.1.card - 1 := by omega
  rfl

/-- **The incidence numbers of a simplicial complex.** The cellular incidence number of two faces is
the simplicial one, multiplied by a unit that depends only on the dimension. -/
theorem incidence_ofFace (τ σ : Face K.toPreAbstractSimplicialComplex) :
    incidence R (ofFace K τ) (ofFace K σ) =
      realizationFaceIncidence R (τ.1.card - 1) * (simplexIncidence τ.1 σ.1 : R) := by
  have hτ : 0 < τ.1.card := Finset.card_pos.mpr (K.isRelLowerSet_faces τ.2).1
  have hσ : 0 < σ.1.card := Finset.card_pos.mpr (K.isRelLowerSet_faces σ.2).1
  have h0 : ¬ τ.1 ⊆ σ.1 ∨ σ.1.card ≠ τ.1.card + 1 → simplexIncidence τ.1 σ.1 = 0 := by
    contrapose!
    intro h
    obtain ⟨v, hv, h⟩ := simplexIncidence_ne_zero_iff.mp h
    exact ⟨h ▸ Finset.erase_subset _ _, by rw [← h, Finset.card_erase_add_one hv]⟩
  by_cases hd : σ.1.card = τ.1.card + 1
  · obtain ⟨n, hn⟩ : ∃ n, τ.1.card = n + 1 := ⟨τ.1.card - 1, by omega⟩
    rw [ofFace_eq K τ hn, ofFace_eq K σ (hd.trans (congrArg (· + 1) hn)), incidence_mk]
    by_cases hs : τ.1 ⊆ σ.1
    · let c : RealizationCell K (n + 1) := ⟨σ, hd.trans (congrArg (· + 1) hn)⟩
      obtain ⟨j, hj⟩ := (c.exists_face_eq_iff_subset ⟨τ, hn⟩).mpr hs
      have hj' : c.1.1.erase (c.vertexEmbedding j) = τ.1 :=
        (c.face_val j).symm.trans (congrArg (fun c : RealizationCell K n => c.1.1) hj)
      have hs' : simplexIncidence τ.1 c.1.1 = (-1) ^ (j : ℕ) := by
        rw [← hj', simplexIncidence_erase (c.vertexEmbedding_mem j),
          card_filter_lt_vertexEmbedding]
      change cellularIncidence _ R n _ ((realizationCellEquiv K (n + 1)).symm c) =
        _ * (simplexIncidence τ.1 c.1.1 : R)
      rw [← hj, cellularIncidence_realization_face_eq_neg_one_pow_mul_realizationFaceIncidence,
        hs', hn, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_comm, Nat.add_sub_cancel]
    · rw [cellularIncidence_realization_eq_zero_of_not_subset _ _ hs, h0 (Or.inl hs),
        Int.cast_zero, mul_zero]
  · rw [h0 (Or.inr hd), Int.cast_zero, mul_zero]
    refine incidence_eq_zero_of_dim R fun h => hd ?_
    rw [dim_ofFace, dim_ofFace] at h
    omega

/-- The coefficients of the cellular boundary are obtained from the simplicial ones by a change of
the basis elements by units. -/
theorem exists_units_incidence_ofFace : ∃ E : ℕ → Rˣ, (∀ n, (E (n + 1) : R) =
      realizationFaceIncidence R n * E n) ∧ ∀ σ τ : Face K.toPreAbstractSimplicialComplex,
    incidence R (ofFace K τ) (ofFace K σ) =
      E (σ.1.card - 1) * (simplexIncidence τ.1 σ.1 : R) * ↑(E (τ.1.card - 1))⁻¹ := by
  choose ε hε using fun n => isUnit_realizationFaceIncidence R n
  let E : ℕ → Rˣ := fun n => n.rec 1 fun n u => ε n * u
  have hE (n : ℕ) : (E (n + 1) : R) = realizationFaceIncidence R n * Units.val (E n) := by
    rw [← hε]
    exact Units.val_mul (ε n) (E n)
  refine ⟨E, hE, fun σ τ => ?_⟩
  rw [incidence_ofFace]
  by_cases h : simplexIncidence τ.1 σ.1 = 0
  · rw [h, Int.cast_zero, mul_zero, mul_zero, zero_mul]
  · obtain ⟨v, hv, h⟩ := simplexIncidence_ne_zero_iff.mp h
    have hτ : 0 < τ.1.card := Finset.card_pos.mpr (K.isRelLowerSet_faces τ.2).1
    have hc : σ.1.card - 1 = τ.1.card - 1 + 1 := by
      have := Finset.card_erase_add_one hv
      rw [h] at this
      omega
    rw [hc, hE, mul_right_comm, Units.mul_inv_cancel_right]

end Simplex

/-! ### The path sum for simplicial complexes -/

section Paths

variable {ι : Type u} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}

/-- The simplicial incidence number of two faces is not zero if and only if the first one is a facet
of the second one. -/
theorem simplexIncidence_ne_zero_iff_covBy {σ τ : Face K} :
    simplexIncidence τ.1 σ.1 ≠ 0 ↔ τ ⋖ σ := by
  rw [simplexIncidence_ne_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    have : τ.1 ⋖ σ.1 := h ▸ Finset.erase_covBy hv
    exact ⟨this.1, fun x h₁ h₂ => this.2 h₁ h₂⟩
  · intro h
    have hc := PosetMatching.card_eq_of_covBy_face h
    obtain ⟨v, hv, hvτ⟩ := Finset.exists_of_ssubset (show τ.1 ⊂ σ.1 from h.lt)
    refine ⟨v, hv, (Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.mpr
      ⟨fun e => hvτ ((congrArg (· ∈ τ.1) e).mp hx), h.le hx⟩) ?_).symm⟩
    rw [Finset.card_erase_of_mem hv]
    omega

namespace PosetMatching

/-- The weights of paths are preserved by ring homomorphisms, if the weights of the matched pairs
have square one. -/
theorem pathWeight_map {P : Type u} [PartialOrder P] {M : PosetMatching P} {R : Type v} {S : Type w}
    [CommRing R] [CommRing S] (f : R →+* S) {w : P → P → R}
    (hw : ∀ a ∈ M.lower, w (M.up a) a * w (M.up a) a = 1) (s t : P) {l : List P}
    (hl : ∀ a ∈ l, a ∈ M.lower) :
    M.pathWeight (fun x y => f (w x y)) s l t = f (M.pathWeight w s l t) := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    have ha := hw a (hl a List.mem_cons_self)
    rw [pathWeight_cons, pathWeight_cons, ih _ fun a ha => hl a (List.mem_cons_of_mem _ ha),
      ringInverse_eq_self ha, ringInverse_eq_self (r := f _) (by rw [← map_mul, ha, map_one])]
    simp only [map_neg, map_mul]

/-- There are only finitely many lists of distinct elements of a finite type. -/
theorem finite_nodup {P : Type*} [Finite P] : {l : List P | l.Nodup}.Finite := by
  classical
  have := Fintype.ofFinite P
  exact Set.finite_coe_iff.mp (inferInstanceAs (Finite {l : List P // l.Nodup}))

/-- The path sums of a finite simplicial complex over any ring are the images of the integral ones.
-/
theorem finsum_simplexIncidence_cast [Finite (Face K)] (M : PosetMatching (Face K)) (R : Type v)
    [CommRing R] (s t : Face K) :
    ∑ᶠ l ∈ {l | M.IsAlternatingPath (fun x y => (simplexIncidence y.1 x.1 : R)) s l t},
        M.pathWeight (fun x y => (simplexIncidence y.1 x.1 : R)) s l t =
      ((∑ᶠ l ∈ {l | M.IsAlternatingPath (fun x y => simplexIncidence y.1 x.1) s l t},
        M.pathWeight (fun x y => simplexIncidence y.1 x.1) s l t : ℤ) : R) := by
  rw [finsum_isAlternatingPath_eq_finsum_covBy fun x y h =>
      simplexIncidence_ne_zero_iff_covBy.mp fun h0 => h (by rw [h0, Int.cast_zero]),
    finsum_isAlternatingPath_eq_finsum_covBy fun x y h => simplexIncidence_ne_zero_iff_covBy.mp h]
  have hfin : {l : List (Face K) | (∀ a ∈ l, a ∈ M.lower) ∧ l.Nodup ∧
      List.Forall₂ (fun x y => y ⋖ x) (s :: l.map M.up) (l ++ [t])}.Finite :=
    finite_nodup.subset fun l hl => hl.2.1
  refine Eq.trans ?_ ((Int.castAddHom R).map_finsum_mem _ hfin).symm
  refine finsum_mem_congr rfl fun l hl => ?_
  exact pathWeight_map (P := Face K) (Int.castRingHom R) (fun a ha => simplexIncidence_mul_self
    (simplexIncidence_ne_zero_iff.mp (simplexIncidence_ne_zero_iff_covBy.mpr (M.covBy_up ha))))
    s t hl.1

end PosetMatching

end Paths

/-- **Discrete Morse theory for simplicial complexes, with incidence numbers.** Let `K` be a finite
simplicial complex with ordered vertices and `M` an acyclic matching on its nonempty faces. The
realization of `K` is homotopy equivalent to a finite CW complex `W` whose cells correspond to the
critical faces. The incidence number of two cells of `W` is, up to a unit that depends only on the
dimension, the sum of the weights of the alternating paths for the simplicial incidence numbers
`±1`. The path sum is an integer that does not depend on the coefficient ring. -/
theorem PosetMatching.IsAcyclic.exists_cwComplex_incidence_realization {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite)
    {M : PosetMatching (Face K.toPreAbstractSimplicialComplex)} (hM : M.IsAcyclic) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
      (_ : K.Realization ≃ₕ W) (κ : M.critical ≃ CellPoset (univ : Set W)),
      RelCWComplex.Finite (univ : Set W) ∧ (∀ σ, (κ σ).dim = σ.1.1.card - 1) ∧
        ∀ (R : Type u) [CommRing R] (σ τ : M.critical), incidence R (κ τ) (κ σ) =
          realizationFaceIncidence R (τ.1.1.card - 1) *
            ((∑ᶠ l ∈ {l | M.IsAlternatingPath (fun x y => simplexIncidence y.1 x.1) σ.1 l τ.1},
              M.pathWeight (fun x y => simplexIncidence y.1 x.1) σ.1 l τ.1 : ℤ) : R) := by
  let _ := realizationCWComplex K
  have := CW.isRegularCW_simplicialRealization K
  have : _root_.Finite (Face K.toPreAbstractSimplicialComplex) := hK
  have : _root_.Finite (CellPoset (univ : Set K.Realization)) :=
    .of_equiv _ (faceEquiv K).toEquiv
  have : RelCWComplex.Finite (univ : Set K.Realization) :=
    RelCWComplex.finite_of_finite_cells (.of_equiv _ sigmaEquiv)
  let e := faceEquiv K
  let N := M.comap e.symm.toOrderEmbedding
  have hN : N.IsAcyclic := hM.comap _
  have hreg : ∀ a ∈ N.lower, IsRegularPair a (N.up a) := fun a ha =>
    isRegularPair_of_isRegularCW (N.covBy_up ha)
  obtain ⟨W, _, _, _, h, j, hW, hh⟩ := hN.exists_isMorseMap hreg
  let c : M.critical ≃ N.critical := e.toEquiv.subtypeEquiv fun a =>
    (M.mem_critical_comap_symm e).symm
  refine ⟨W, inferInstance, inferInstance, inferInstance,
    (Homeomorph.Set.univ K.Realization).symm.toHomotopyEquiv.trans h, c.trans hh.cellPosetEquiv, hW,
    fun σ => rfl, fun R _ σ τ => ?_⟩
  refine (hh.incidence_eq (hN.isMorse_boundary hreg R) (c σ) (c τ)).trans ?_
  refine (M.finsum_pathWeight_comap_symm e (fun x y => incidence R y x) σ.1 τ.1).trans ?_
  obtain ⟨E, hE, hw⟩ := exists_units_incidence_ofFace K R
  let s : Face K.toPreAbstractSimplicialComplex → Face K.toPreAbstractSimplicialComplex → R :=
    fun x y => (simplexIncidence y.1 x.1 : R)
  have hw' : (fun x y => incidence R (e y) (e x)) =
      fun x y => E (x.1.card - 1) * s x y * ↑(E (y.1.card - 1))⁻¹ := by
    funext x y
    exact hw x y
  have hu : ∀ a ∈ M.lower, IsUnit (s (M.up a) a) := fun a ha =>
    IsUnit.map (Int.castRingHom R) (.of_mul_eq_one _ (simplexIncidence_mul_self
      (simplexIncidence_ne_zero_iff.mp (simplexIncidence_ne_zero_iff_covBy.mpr (M.covBy_up ha)))))
  have hsum : ∑ᶠ l ∈ {l | M.IsAlternatingPath (fun x y => incidence R (e y) (e x)) σ.1 l τ.1},
      M.pathWeight (fun x y => incidence R (e y) (e x)) σ.1 l τ.1 =
        E (σ.1.1.card - 1) * (∑ᶠ l ∈ {l | M.IsAlternatingPath s σ.1 l τ.1},
          M.pathWeight s σ.1 l τ.1) * ↑(E (τ.1.1.card - 1))⁻¹ := by
    have hfin : {l | M.IsAlternatingPath s σ.1 l τ.1}.Finite :=
      PosetMatching.finite_nodup.subset fun l hl => hl.2.1
    have hset : {l | M.IsAlternatingPath (fun x y => E (x.1.card - 1) * s x y *
        ↑(E (y.1.card - 1))⁻¹) σ.1 l τ.1} = {l | M.IsAlternatingPath s σ.1 l τ.1} :=
      Set.ext fun l =>
        PosetMatching.isAlternatingPath_rescale s (fun x => E (x.1.card - 1)) σ.1 τ.1 l
    rw [hw', hset, mul_finsum_mem' _ _ hfin, finsum_mem_mul' _ _ hfin]
    exact finsum_mem_congr rfl fun l hl =>
      PosetMatching.pathWeight_rescale s (fun x => E (x.1.card - 1)) hu σ.1 τ.1 l hl.1
  have hτ : 0 < τ.1.1.card := Finset.card_pos.mpr (K.isRelLowerSet_faces τ.1.2).1
  rw [← M.finsum_simplexIncidence_cast R]
  by_cases hd : σ.1.1.card = τ.1.1.card + 1
  · have hc : σ.1.1.card - 1 = τ.1.1.card - 1 + 1 := by omega
    rw [hsum, hc, hE, mul_right_comm, Units.mul_inv_cancel_right]
  · have h0 : incidence R (hh.cellPosetEquiv (c τ)) (hh.cellPosetEquiv (c σ)) = 0 := by
      refine incidence_eq_zero_of_dim R fun h => hd ?_
      have h' : σ.1.1.card - 1 = τ.1.1.card - 1 + 1 := h
      omega
    have h1 := ((hh.incidence_eq (hN.isMorse_boundary hreg R) (c σ) (c τ)).trans
      ((M.finsum_pathWeight_comap_symm e (fun x y => incidence R y x) σ.1 τ.1).trans
        hsum)).symm.trans h0
    rw [Units.mul_left_eq_zero, Units.mul_right_eq_zero] at h1
    rw [hsum, h1, mul_zero, mul_zero, zero_mul]

end TopComb
