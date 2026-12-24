module

public import TopComb.BurnsideRing.TornehaveUnits.IndexTwoFixedSpaces
public import TopComb.BurnsideRing.TornehaveUnits.UnitOperations
public import TopComb.GroupTheory.PlaneCentralizer
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Units of the Burnside ring and noncentral normal subgroups `ℤ/2 × ℤ/2`

Let `G` be a finite 2-group with a normal subgroup `E ≅ ℤ/2 × ℤ/2` which is not contained in the
center. Then `E = {1, z, l, zl}`, where `z` is central, the centralizer `C` of `E` has index 2, and
`l` and `zl` are conjugate by each element outside `C` (`FourGroup`).

Let `x` be a unit of the Burnside ring `A(G)` with `φ_H(x) = 1` for all `H` which contain `z`.

* `φ_K(x) = φ_{K⟨l⟩}(x) φ_{K⟨zl⟩}(x)` for `K ≤ C` (`FourGroup.mark_eq_mul`).
* `φ_K(x) = φ_{(K ∩ C)⟨l⟩}(x)` if `K` is not contained in `C` (`FourGroup.mark_eq_of_not_le`). This
  is a consequence of the congruence mod 8 for the group `KE/(K ∩ C)`.
* Hence, if the unit `v` of `A(C)` with the marks `φ_K(v) = φ_{K⟨l⟩}(x)` comes from a real
  representation `W` of `C`, then `x` comes from the induced representation `Ind_C^G W`
  (`FourGroup.isRealized`).

An arbitrary unit `x` is multiplied by the unit which is inflated from `G/⟨z⟩` and has the marks
`φ_{H⟨z⟩}(x)`; the product has the property above (`isRealized_of_normal_plane`).
-/

@[expose] public section

noncomputable section

open Module TauCeti Subgroup TopComb.BorelSmith

universe u

namespace TopComb.TornehaveUnits

open BurnsideRing

variable {G : Type u} [Group G]

/-- The normal subgroup `E` of `G` consists of the four different elements `1`, `z`, `l` and `zl`,
all with square `1`. The element `z` is central, and `l` is centralized by the subgroup `C` of index
2 and conjugate to `zl` by the elements outside `C`. -/
structure FourGroup (E C : Subgroup G) (z l : G) : Prop where
  card : Nat.card E = 4
  z_mem : z ∈ E
  l_mem : l ∈ E
  z_ne : z ≠ 1
  l_ne : l ≠ 1
  l_ne_z : l ≠ z
  z_central : z ∈ center G
  z_sq : z * z = 1
  l_sq : l * l = 1
  index : C.index = 2
  E_le : E ≤ C
  comm : ∀ g ∈ C, g * l = l * g
  conj : ∀ g ∉ C, g * l * g⁻¹ = z * l

namespace FourGroup

variable {E C : Subgroup G} {z l : G} (D : FourGroup E C z l)

include D

/-- The map from `{0, 1, 2, 3}` to `E` with the values `1`, `z`, `l`, `zl` is bijective. -/
theorem bijective_elements : Function.Bijective
    (![1, ⟨z, D.z_mem⟩, ⟨l, D.l_mem⟩, ⟨z * l, mul_mem D.z_mem D.l_mem⟩] : Fin 4 → E) := by
  have h1 : z * l ≠ 1 := fun h => D.l_ne_z (mul_left_cancel (h.trans D.z_sq.symm))
  have h2 : z * l ≠ z := fun h => D.l_ne (mul_eq_left.1 h)
  have h3 : z * l ≠ l := fun h => D.z_ne (mul_eq_right.1 h)
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [D.card]; decide)
  have := Fintype.ofFinite E
  refine (Fintype.bijective_iff_injective_and_card _).2
    ⟨?_, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, D.card]⟩
  have hz := D.z_ne
  have hl := D.l_ne
  have hlz := D.l_ne_z
  intro i j h
  have h' := congrArg Subtype.val h
  clear h
  revert h'
  fin_cases i <;> fin_cases j <;> intro h' <;> first
    | rfl
    | exact absurd h' ‹_›
    | exact absurd h'.symm ‹_›

/-- A sum over `E = {1, z, l, zl}`. -/
theorem sum_elements (F : E → ℤ) [Fintype E] :
    ∑ e, F e = F 1 + F ⟨z, D.z_mem⟩ + F ⟨l, D.l_mem⟩ + F ⟨z * l, mul_mem D.z_mem D.l_mem⟩ := by
  rw [← (Equiv.ofBijective _ D.bijective_elements).sum_comp F, Fin.sum_univ_four]
  rfl

/-- Each element of `E` is a product of a power of `z` and a power of `l`. -/
theorem mem_of_mem {H : Subgroup G} (hz : z ∈ H) (hl : l ∈ H) : E ≤ H := by
  intro e he
  obtain ⟨i, hi⟩ := D.bijective_elements.2 ⟨e, he⟩
  have hi' := congrArg Subtype.val hi
  rw [← show _ = e from hi']
  fin_cases i
  · exact one_mem H
  · exact hz
  · exact hl
  · exact mul_mem hz hl

/-- `z ∈ C`. -/
theorem z_mem_C : z ∈ C := D.E_le D.z_mem

/-- `l ∈ C`. -/
theorem l_mem_C : l ∈ C := D.E_le D.l_mem

/-- The subgroup `⟨l⟩` of `C` is normal. -/
theorem normal_l : (zpowers (⟨l, D.l_mem_C⟩ : C)).Normal :=
  normal_of_le_center (zpowers_le.2 (mem_center_iff.2 fun g => Subtype.ext (D.comm g g.2)))

/-- The elements of `C` centralize `E`; in particular `l` normalizes the subgroups of `C`. -/
theorem l_mem_normalizer {K : Subgroup G} (hK : K ≤ C) : l ∈ normalizer (K : Set G) := by
  refine mem_normalizer_iff.2 fun h => ⟨fun hh => ?_, fun hh => ?_⟩
  · rwa [← D.comm h (hK hh), mul_inv_cancel_right]
  · have h1 := D.comm _ (hK hh)
    have h2 : l * h * l⁻¹ = h := by
      have h3 : l * h = l * (l * h * l⁻¹) := by rw [← h1, inv_mul_cancel_right]
      exact (mul_left_cancel h3).symm
    rwa [h2] at hh

/-- Conjugation by `l` acts trivially on the subgroups of `C`. -/
theorem map_conj_l {K : Subgroup G} (hK : K ≤ C) : K.map (MulAut.conj l).toMonoidHom = K :=
  mem_normalizer_iff_map_conj_eq.1 (D.l_mem_normalizer hK)

variable [Finite G] {x : BurnsideRing G} (hx : HasSignMarks x)
  (hz : ∀ H : Subgroup G, z ∈ H → mark H x = 1)

include hx hz

/-- `φ_K(x) = φ_{K⟨l⟩}(x) φ_{K⟨zl⟩}(x)` for `K ≤ C`. -/
theorem mark_eq_mul {K : Subgroup G} (hK : K ≤ C) :
    mark K x = mark (K ⊔ zpowers l) x * mark (K ⊔ zpowers (z * l)) x := by
  have h := mark_eq_mul_of_involutions hx K D.z_sq D.l_sq (mem_center_iff.1 D.z_central l).symm
    (center_le_normalizer _ D.z_central) (D.l_mem_normalizer hK)
  rwa [hz _ (mem_sup_right (mem_zpowers z)), one_mul] at h

omit hx hz in
/-- `φ_{s⁻¹Ks⟨l⟩}(x) = φ_{K⟨zl⟩}(x)` for `s ∉ C`. -/
theorem mark_conj_l (x : BurnsideRing G) {s : G} (hs : s ∉ C) (K : Subgroup G) :
    mark (K.map (MulAut.conj s⁻¹).toMonoidHom ⊔ zpowers l) x =
      mark (K ⊔ zpowers (z * l)) x := by
  rw [← mark_conj_sup_zpowers s⁻¹ K (z * l) x, ← D.conj s hs]
  congr 4
  group

/-- **The marks at the subgroups which are not contained in `C`**:
`φ_K(x) = φ_{(K ∩ C)⟨l⟩}(x)`. -/
theorem mark_eq_of_not_le [E.Normal] {K : Subgroup G} (hK : ¬ K ≤ C) :
    mark K x = mark (K ⊓ C ⊔ zpowers l) x := by
  classical
  have := normal_of_index_eq_two D.index
  have := Fintype.ofFinite E
  have := Fintype.ofFinite K
  set K₀ := K ⊓ C with hK₀
  have hK₀C : K₀ ≤ C := inf_le_right
  obtain ⟨s, hsK, hs⟩ := IsConcreteLE.not_le_iff_exists.1 hK
  -- the subgroup `K ∩ C` is normalized by `K` and by `E`
  have hn (k : G) (hk : k ∈ K) : k ∈ normalizer (K₀ : Set G) :=
    mem_normalizer_iff.2 fun g => and_congr (mem_normalizer_iff.1 (le_normalizer hk) g)
      (mem_normalizer_iff.1 (by rw [normalizer_eq_top]; exact mem_top k) g)
  have hnE : E ≤ normalizer (K₀ : Set G) :=
    D.mem_of_mem (center_le_normalizer _ D.z_central) (D.l_mem_normalizer hK₀C)
  let f : E ⋊[MulAut.conjNormal.comp K.subtype] K →* G :=
    SemidirectProduct.lift E.subtype K.subtype fun k => by
      ext e
      rfl
  let : Fintype (E ⋊[MulAut.conjNormal.comp K.subtype] K) :=
    Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  have h := card_dvd_sum_mark_sup_zpowers K₀ f
    (fun q => mul_mem (hnE q.1.2) (hn _ q.2.2)) x
  -- the terms for `k ∈ K ∩ C`
  have hin (k : K) (hk : (k : G) ∈ C) :
      ∑ e : E, mark (K₀ ⊔ zpowers (e * k : G)) x =
        mark K₀ x + 1 + 2 * mark (K₀ ⊔ zpowers l) x := by
    have hkK : (k : G) ∈ K₀ := ⟨k.2, hk⟩
    have h1 (e : G) : K₀ ⊔ zpowers (e * k) = K₀ ⊔ zpowers e := by
      refine le_antisymm (sup_le le_sup_left (zpowers_le.2 ?_))
        (sup_le le_sup_left (zpowers_le.2 ?_))
      · exact mul_mem (mem_sup_right (mem_zpowers e)) (mem_sup_left hkK)
      · have h2 : e = e * k * (k : G)⁻¹ := (mul_inv_cancel_right _ _).symm
        rw [h2]
        exact mul_mem (mem_sup_right (by rw [mul_inv_cancel_right]; exact mem_zpowers _))
          (mem_sup_left (inv_mem hkK))
    have h2 : mark (K₀ ⊔ zpowers (z * l)) x = mark (K₀ ⊔ zpowers l) x := by
      rw [← D.mark_conj_l x hs K₀, show K₀.map (MulAut.conj s⁻¹).toMonoidHom = K₀ from
        mem_normalizer_iff_map_conj_eq.1 (hn _ (inv_mem hsK))]
    simp only [h1]
    rw [D.sum_elements]
    dsimp only
    rw [h2, hz _ (mem_sup_right (mem_zpowers z)), coe_one, zpowers_one_eq_bot, sup_bot_eq]
    ring
  -- the terms for `k ∉ C`
  have hout (k : K) (hk : (k : G) ∉ C) :
      ∑ e : E, mark (K₀ ⊔ zpowers (e * k : G)) x = 2 * mark K x + 2 := by
    have hkl : (k : G) * l = z * l * k := by rw [← D.conj k hk, inv_mul_cancel_right]
    have h1 : K₀ ⊔ zpowers (k : G) = K := by
      refine le_antisymm (sup_le inf_le_left (zpowers_le.2 k.2)) fun g hg => ?_
      by_cases hgC : g ∈ C
      · exact mem_sup_left ⟨hg, hgC⟩
      · have h2 : g = g * (k : G)⁻¹ * k := (inv_mul_cancel_right _ _).symm
        rw [h2]
        refine mul_mem (mem_sup_left ⟨K.mul_mem hg (K.inv_mem k.2), ?_⟩)
          (mem_sup_right (mem_zpowers _))
        exact (mul_mem_iff_of_index_two D.index).2
          (iff_of_false hgC fun h => hk (by simpa using C.inv_mem h))
    have h2 : mark (K₀ ⊔ zpowers (z * k)) x = mark K x := by
      have h3 : l * k * l⁻¹ = z * k := by
        have h4 : z * k * l = l * k := by
          rw [mul_assoc, hkl, ← mul_assoc, ← mul_assoc, D.z_sq, one_mul]
        rw [← h4, mul_inv_cancel_right]
      have h5 := mark_conj_sup_zpowers l K₀ k x
      rwa [D.map_conj_l hK₀C, h1, h3] at h5
    have hk2 : (k : G) * k ∈ K₀ :=
      ⟨mul_mem k.2 k.2, by rw [← sq]; exact sq_mem_of_index_two D.index _⟩
    have h6 (e : G) (he : (e * k) * (e * k) = z * (k * k)) :
        mark (K₀ ⊔ zpowers (e * k)) x = 1 := by
      refine hz _ ?_
      have h7 : z = (e * k) * (e * k) * ((k : G) * k)⁻¹ := by rw [he, mul_inv_cancel_right]
      have h8 : e * k ∈ K₀ ⊔ zpowers (e * k) := mem_sup_right (mem_zpowers _)
      have h9 : (e * k) * (e * k) * ((k : G) * k)⁻¹ ∈ K₀ ⊔ zpowers (e * k) :=
        mul_mem (mul_mem h8 h8) (mem_sup_left (inv_mem hk2))
      rwa [← h7] at h9
    have hzl := mem_center_iff.1 D.z_central
    have hl1 : (l * k) * (l * k) = z * (k * k) := by
      calc l * k * (l * k) = l * (k * l) * k := by group
        _ = (l * z) * l * (k * k) := by rw [hkl]; group
        _ = z * (l * l) * (k * k) := by rw [hzl l]; group
        _ = z * (k * k) := by rw [D.l_sq, mul_one]
    have hl2 : (z * l * k) * (z * l * k) = z * (k * k) := by
      calc z * l * k * (z * l * k) = z * (l * (k * z) * l * k) := by group
        _ = z * ((l * z) * k * l * k) := by rw [hzl k]; group
        _ = (z * z) * ((l * k) * (l * k)) := by rw [hzl l]; group
        _ = z * (k * k) := by rw [D.z_sq, one_mul, hl1]
    rw [D.sum_elements]
    dsimp only
    rw [h2, h6 l hl1, h6 (z * l) hl2, coe_one, one_mul, h1]
    ring
  -- the sum over all elements
  have hcard : Fintype.card (E ⋊[MulAut.conjNormal.comp K.subtype] K) = 4 * Fintype.card K := by
    rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod,
      ← Nat.card_eq_fintype_card (α := E), D.card]
  have hsum : ∑ q, mark (K₀ ⊔ zpowers (f q)) x =
      ∑ k : K, ∑ e : E, mark (K₀ ⊔ zpowers (e * k : G)) x := by
    rw [← Fintype.sum_prod_type_right (fun q : E × K => mark (K₀ ⊔ zpowers (q.1 * q.2 : G)) x)]
    exact Fintype.sum_equiv SemidirectProduct.equivProd _ _ fun q => rfl
  have hhalf : Fintype.card K = 2 * (Finset.univ.filter fun k : K => (k : G) ∈ C).card := by
    rw [← Nat.card_eq_fintype_card, card_eq_two_mul_card_inf D.index hK]
    congr 1
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun g => ⟨⟨g, g.2.1⟩, g.2.2⟩
        invFun := fun g => ⟨g.1, g.1.2, g.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hhalf' : (Finset.univ.filter fun k : K => (k : G) ∉ C).card =
      (Finset.univ.filter fun k : K => (k : G) ∈ C).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
      fun k : K => (k : G) ∈ C
    rw [Finset.card_univ] at h1
    omega
  have hpos : 0 < (Finset.univ.filter fun k : K => (k : G) ∈ C).card := by
    have := Fintype.card_pos (α := K)
    omega
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not _ (fun k : K => (k : G) ∈ C),
    Finset.sum_congr rfl fun k hk => hin k (Finset.mem_filter.1 hk).2,
    Finset.sum_congr rfl fun k hk => hout k (Finset.mem_filter.1 hk).2,
    Finset.sum_const, Finset.sum_const, hhalf', ← smul_add, hcard, hhalf, nsmul_eq_mul,
    ← mul_assoc, Nat.cast_mul, mul_comm] at h
  have h8 := Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 hpos.ne') h
  revert h8
  rcases hx K₀ with h1 | h1 <;> rcases hx K with h2 | h2 <;>
    rcases hx (K₀ ⊔ zpowers l) with h3 | h3 <;> rw [h1, h2, h3] <;> decide

/-- **The induced representation.** If the units of `A(C)` come from real representations, then so
does `x`: for a representation `W` of `C` with `(-1)^(dim W^K) = φ_{K⟨l⟩}(x)` one has
`x = e(Ind_C^G W)`. -/
theorem isRealized [E.Normal]
    (hC : ∀ y : BurnsideRing C, HasSignMarks y → IsRealized y) : IsRealized x := by
  have := D.normal_l
  let v : BurnsideRing C := inflatePart (zpowers ⟨l, D.l_mem_C⟩) (res C.subtype x)
  have hv (K : Subgroup C) : mark K v = mark (K.map C.subtype ⊔ zpowers l) x := by
    rw [mark_inflatePart, mark_res, Subgroup.map_sup, MonoidHom.map_zpowers]
    rfl
  obtain ⟨W, hW⟩ := hC v fun K => by rw [hv]; exact hx _
  obtain ⟨s, hs⟩ : ∃ s, s ∉ C := by
    by_contra! h
    have h1 := D.index
    rw [(eq_top_iff' C).2 h, index_top] at h1
    exact absurd h1 (by decide)
  refine ⟨indFDRep W, fun K => ?_⟩
  by_cases hK : K ≤ C
  · have := normal_of_index_eq_two D.index
    have hK' : K.map (MulAut.conj s⁻¹).toMonoidHom ≤ C := by
      rintro _ ⟨k, hk, rfl⟩
      exact this.conj_mem k (hK hk) s⁻¹
    rw [finrank_repFixedSpace_ind_of_le D.index hs W hK, pow_add, ← hW, ← hW, hv, hv,
      subgroupOf_map_subtype, subgroupOf_map_subtype, inf_of_le_left hK, inf_of_le_left hK',
      D.mark_conj_l x hs, D.mark_eq_mul hx hz hK]
  · rw [finrank_repFixedSpace_ind_of_not_le D.index W hK, ← hW, hv, subgroupOf_map_subtype,
      D.mark_eq_of_not_le hx hz hK]

end FourGroup

/-- In a finite 2-group a normal subgroup `E ≅ ℤ/2 × ℤ/2` which is not central consists of `1`, a
central element `z`, and two elements `l` and `zl` which are conjugate by the elements outside the
centralizer of `E`; this centralizer has index 2. -/
theorem exists_fourGroup [Finite G] (hG : IsPGroup 2 G) {E : Subgroup G} [E.Normal]
    (e : E ≃* Plane 2) (hE : ¬ E ≤ center G) :
    ∃ z l : G, FourGroup E (centralizer (E : Set G)) z l := by
  have := hG.isNilpotent
  have hcard : Nat.card E = 2 ^ 2 := (Nat.card_congr e.toEquiv).trans (card_plane 2)
  have hsq (g : G) (hg : g ∈ E) : g * g = 1 := by
    have h : ∀ i : Plane 2, i * i = 1 := by decide
    have h1 : (⟨g, hg⟩ : E) * ⟨g, hg⟩ = 1 := e.injective (by rw [map_mul, h, map_one])
    exact congrArg Subtype.val h1
  have hne : E ≠ ⊥ := by
    rintro rfl
    exact hE bot_le
  obtain ⟨⟨z, hzE, hzZ⟩, hz⟩ :=
    ne_bot_iff_exists_ne_one.1 (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  have hz1 : z ≠ 1 := fun h => hz (Subtype.ext h)
  obtain ⟨l, hlE, hlZ⟩ := IsConcreteLE.not_le_iff_exists.1 hE
  have hl1 : l ≠ 1 := fun h => hlZ (h ▸ one_mem _)
  have hlz : l ≠ z := fun h => hlZ (h ▸ hzZ)
  have hcomm : ∀ a ∈ E, ∀ b ∈ E, b * a = a * b := by
    intro a ha b hb
    have h1 : (⟨b, hb⟩ : E) * ⟨a, ha⟩ = ⟨a, ha⟩ * ⟨b, hb⟩ :=
      e.injective (by rw [map_mul, map_mul, mul_comm])
    exact congrArg Subtype.val h1
  -- the elements of `E`
  have hmem (g : G) (hg : g ∈ E) : g = 1 ∨ g = z ∨ g = l ∨ g = z * l := by
    classical
    by_contra! h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h5 : z * l ≠ 1 := fun h => hlz (mul_left_cancel (h.trans (hsq z hzE).symm))
    have h6 : z * l ≠ z := fun h => hl1 (mul_eq_left.1 h)
    have h7 : z * l ≠ l := fun h => hz1 (mul_eq_right.1 h)
    let S : Finset G := {1, z, l, z * l, g}
    have h8 : S.card = 5 := by
      unfold S
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.2 h4.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h7.symm, h3.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hlz.symm, h6.symm, h2.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hz1.symm, hl1.symm, h5.symm, h1.symm⟩
    have h9 : (S : Set G) ⊆ E := by
      intro a ha
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact one_mem E
      · exact hzE
      · exact hlE
      · exact mul_mem hzE hlE
      · exact hg
    have h10 := Set.ncard_le_ncard h9 (Set.toFinite _)
    rw [Set.ncard_coe_finset, h8, ← Nat.card_coe_set_eq] at h10
    exact absurd (h10.trans_eq hcard) (by decide)
  refine ⟨z, l, hcard, hzE, hlE, hz1, hl1, hlz, hzZ, hsq z hzE, hsq l hlE,
    index_centralizer_plane hcard hE, fun a ha => mem_centralizer_iff.2 (hcomm a ha),
    fun g hg => (mem_centralizer_iff.1 hg l hlE).symm, fun g hg => ?_⟩
  rcases hmem _ ((inferInstance : E.Normal).conj_mem l hlE g) with h | h | h | h
  · exact absurd (conj_eq_one_iff.1 h) hl1
  · refine absurd ?_ hlz
    rw [mul_inv_eq_iff_eq_mul, ← mem_center_iff.1 hzZ g] at h
    exact mul_left_cancel h
  · refine absurd (mem_centralizer_iff.2 fun a ha => ?_) hg
    have hgl : g * l = l * g := mul_inv_eq_iff_eq_mul.1 h
    have hgz := mem_center_iff.1 hzZ g
    rcases hmem a ha with rfl | rfl | rfl | rfl
    · rw [one_mul, mul_one]
    · exact hgz.symm
    · exact hgl.symm
    · rw [mul_assoc, ← hgl, ← mul_assoc, ← hgz, mul_assoc]
  · exact h

/-- **Noncentral normal subgroups `ℤ/2 × ℤ/2`.** Let `E ≅ ℤ/2 × ℤ/2` be a normal subgroup of the
finite 2-group `G` which is not central. If the units of `A(G/N)` for the normal subgroups `N ≠ 1`
and the units of `A(C)` for the proper subgroups `C` of `G` come from real representations, then the
units of `A(G)` do so, too. -/
theorem isRealized_of_normal_plane [Finite G] (hG : IsPGroup 2 G) {E : Subgroup G} [E.Normal]
    (e : E ≃* Plane 2) (hE : ¬ E ≤ center G)
    (hN : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → ∀ y : BurnsideRing (G ⧸ N), HasSignMarks y →
      IsRealized y)
    (hC : ∀ C : Subgroup G, C ≠ ⊤ → ∀ y : BurnsideRing C, HasSignMarks y → IsRealized y)
    {x : BurnsideRing G} (hx : HasSignMarks x) : IsRealized x := by
  obtain ⟨z, l, D⟩ := exists_fourGroup hG e hE
  have := normal_of_le_center (zpowers_le.2 D.z_central)
  exact isRealized_of_mul_inflatePart (N := zpowers z)
    (hN _ (by rw [Ne, zpowers_eq_bot]; exact D.z_ne)) hx fun y hy hz =>
      D.isRealized hy (fun H h => hz H (zpowers_le.2 h)) (hC _ fun h => by
        have h1 := D.index
        rw [h, index_top] at h1
        exact absurd h1 (by decide))

end TopComb.TornehaveUnits
