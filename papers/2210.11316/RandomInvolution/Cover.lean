module

public import RandomInvolution.Quotient
public import TopComb.Index.OrbitCover

@[expose] public section

/-!
# `|Z̃(G)| → |Z(G)|` is a double cover

The quotient map `proj G : |Z̃(G)| → |Z(G)|`, `x ↦ (v ↦ x(v⁺) + x(v⁻))`, is a principal
`ℤˣ`-cover whose deck transformation is the involution `ι` (`theorem_11_cover`, the second
sentence of Theorem 11 of arXiv:2210.11316).

* `ι` has no fixed point: a point of `|Z̃(G)|` never charges both `v⁺` and `v⁻`.
* `proj G` is onto: a point of `|Z(G)|` is supported on a face of `Z(G)`, which by
  `theorem_11` is the image of a face of `Z̃(G)`; the weights are put on that face.
* The fibers are the orbits of `ι`: for a point `x` and two distinct vertices `u`, `w` in the
  support of `proj G x`, `u` and `w` are charged on the same sign iff they are adjacent in `G`
  (`sign_iff_adj`), so the signs are determined by the sign of one vertex.
-/

noncomputable section
open Finset TopComb

namespace RandomInvolution

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

section Points

variable {G}

omit [DecidableEq V] [DecidableRel G.Adj]

theorem nonneg (x : Ztilde G) (i : Signed.Label V) : 0 ≤ x.val i := x.2.1.1 i

theorem sum_eq_one (x : Ztilde G) : ∑ i, x.val i = 1 := x.2.1.2

theorem rel_of_ne_zero (x : Ztilde G) {i j : Signed.Label V} (hi : x.val i ≠ 0)
    (hj : x.val j ≠ 0) : sepRel G i j :=
  x.2.2 i j hi hj

/-- A point of `|Z̃(G)|` never charges both `v⁺` and `v⁻`. -/
theorem inl_eq_zero_or (x : Ztilde G) (v : V) : x.val (.inl v) = 0 ∨ x.val (.inr v) = 0 := by
  by_contra! h
  exact (rel_of_ne_zero x h.1 h.2).1 rfl

theorem iota_ne (x : Ztilde G) : iota G x ≠ x := by
  intro h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero ((sum_eq_one x).trans_ne one_ne_zero)
  have h' (j : Signed.Label V) : (iota G x).val j = x.val j := congrFun (congrArg Subtype.val h) j
  rcases i with v | v
  · rcases inl_eq_zero_or x v with h0 | h0
    · exact hi h0
    · exact hi ((h' (.inl v)).symm.trans h0)
  · rcases inl_eq_zero_or x v with h0 | h0
    · exact hi ((h' (.inr v)).symm.trans h0)
    · exact hi h0

theorem add_ne_zero_iff (x : Ztilde G) (v : V) :
    x.val (.inl v) + x.val (.inr v) ≠ 0 ↔ x.val (.inl v) ≠ 0 ∨ x.val (.inr v) ≠ 0 := by
  rw [Ne, add_eq_zero_iff_of_nonneg (nonneg x _) (nonneg x _)]
  tauto

end Points

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The support of a point of `|Z̃(G)|` is a face of `Z̃(G)`. -/
theorem support_mem_faces (x : Ztilde G) :
    univ.filter (fun i => x.val i ≠ 0) ∈
      (FlagComplex.complex (sepData G) (sepData_refl G)).faces := by
  refine ⟨?_, fun i hi j hj => rel_of_ne_zero x (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero ((sum_eq_one x).trans_ne one_ne_zero)
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

theorem proj_mem (x : Ztilde G) : (fun v => x.val (.inl v) + x.val (.inr v)) ∈ Zpoints G := by
  refine ⟨⟨fun v => add_nonneg (nonneg x _) (nonneg x _), ?_⟩, ?_⟩
  · rw [sum_add_distrib, ← Fintype.sum_sum_type]
    exact sum_eq_one x
  · rw [← theorem_11]
    refine ⟨_, support_mem_faces G x, ?_⟩
    ext v
    simp only [image_base, mem_union, mem_toLeft, mem_toRight, mem_filter, mem_univ, true_and]
    exact (add_ne_zero_iff x v).symm

/-- The quotient map `|Z̃(G)| → |Z(G)|`, `x ↦ (v ↦ x(v⁺) + x(v⁻))`. -/
def proj : C(Ztilde G, Zpoints G) where
  toFun x := ⟨fun v => x.val (.inl v) + x.val (.inr v), proj_mem G x⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun v =>
    Continuous.add (f := fun x : Ztilde G => x.val (.inl v)) (g := fun x => x.val (.inr v))
      ((continuous_apply _).comp continuous_subtype_val)
      ((continuous_apply _).comp continuous_subtype_val)) _

theorem proj_apply (x : Ztilde G) (v : V) :
    (proj G x).val v = x.val (.inl v) + x.val (.inr v) := rfl

theorem proj_iota (x : Ztilde G) : proj G (iota G x) = proj G x :=
  Subtype.ext (funext fun _ => add_comm _ _)

theorem proj_surjective : Function.Surjective (proj G) := by
  rintro ⟨y, hy, hZ⟩
  rw [← theorem_11] at hZ
  obtain ⟨ω, hω, hωy⟩ := hZ
  let x : Signed.Label V → ℝ := fun i => if i ∈ ω then y (Signed.base i) else 0
  have hsum (v : V) : x (.inl v) + x (.inr v) = y v := by
    by_cases hv : y v = 0
    · simp [x, hv]
    · have hv' : v ∈ ω.image Signed.base := by simpa [hωy] using hv
      rw [image_base, mem_union, mem_toLeft, mem_toRight] at hv'
      have hno : ¬ (Sum.inl v ∈ ω ∧ Sum.inr v ∈ ω) := fun h => (hω.2 _ h.1 _ h.2).1 rfl
      rcases hv' with h | h
      · have h' : Sum.inr v ∉ ω := fun h' => hno ⟨h, h'⟩
        simp [x, h, h']
      · have h' : Sum.inl v ∉ ω := fun h' => hno ⟨h', h⟩
        simp [x, h, h']
  have hx : x ∈ Ztilde G := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i j hi hj => ?_⟩
    · simp only [x]
      split_ifs
      · exact hy.1 _
      · exact le_rfl
    · rw [Fintype.sum_sum_type, ← sum_add_distrib]
      simp_rw [hsum]
      exact hy.2
    · have hi' : i ∈ ω := by
        by_contra h
        simp [x, h] at hi
      have hj' : j ∈ ω := by
        by_contra h
        simp [x, h] at hj
      exact hω.2 i hi' j hj'
  exact ⟨⟨x, hx⟩, Subtype.ext (funext hsum)⟩

/-- For two distinct vertices `u`, `w` in the support of `proj G x`, `x` charges `u⁺` and `w⁺`
alike iff `u` and `w` are adjacent in `G`. -/
theorem sign_iff_adj (x : Ztilde G) {u w : V} (huw : u ≠ w) (hu : (proj G x).val u ≠ 0)
    (hw : (proj G x).val w ≠ 0) :
    (x.val (.inl u) ≠ 0 ↔ x.val (.inl w) ≠ 0) ↔ G.Adj u w := by
  rw [proj_apply, add_ne_zero_iff] at hu hw
  by_cases hu' : x.val (.inl u) ≠ 0 <;> by_cases hw' : x.val (.inl w) ≠ 0
  · exact iff_of_true (iff_of_true hu' hw') ((rel_of_ne_zero x hu' hw').resolve_left huw)
  · exact iff_of_false (fun h => hw' (h.mp hu')) (rel_of_ne_zero x hu' (hw.resolve_left hw')).2
  · exact iff_of_false (fun h => hu' (h.mpr hw')) (rel_of_ne_zero x (hu.resolve_left hu') hw').2
  · exact iff_of_true (iff_of_false hu' hw')
      ((rel_of_ne_zero x (hu.resolve_left hu') (hw.resolve_left hw')).resolve_left huw)

/-- Two points with the same image whose signs agree at one vertex of the support are equal. -/
theorem eq_of_proj_eq {x x' : Ztilde G} (h : proj G x = proj G x') {u : V}
    (hu : (proj G x).val u ≠ 0) (hs : x.val (.inl u) ≠ 0 ↔ x'.val (.inl u) ≠ 0) : x = x' := by
  have hy (v : V) : x.val (.inl v) + x.val (.inr v) = x'.val (.inl v) + x'.val (.inr v) :=
    congrFun (congrArg Subtype.val h) v
  -- the signs agree at every vertex
  have hsign (v : V) : x.val (.inl v) ≠ 0 ↔ x'.val (.inl v) ≠ 0 := by
    by_cases hv : (proj G x).val v = 0
    · rw [proj_apply, add_eq_zero_iff_of_nonneg (nonneg x _) (nonneg x _)] at hv
      have hv' := hy v
      rw [hv.1, hv.2, add_zero, eq_comm,
        add_eq_zero_iff_of_nonneg (nonneg x' _) (nonneg x' _)] at hv'
      simp [hv.1, hv'.1]
    · by_cases huv : u = v
      · exact huv ▸ hs
      · have h₁ := sign_iff_adj G x huv hu hv
        have h₂ := sign_iff_adj G x' huv (h ▸ hu) (h ▸ hv)
        tauto
  apply Subtype.ext
  funext i
  rcases i with v | v
  · by_cases hv : x.val (.inl v) = 0
    · have hv' : x'.val (.inl v) = 0 := by simpa [hv] using hsign v
      rw [hv, hv']
    · have hv' : x'.val (.inl v) ≠ 0 := (hsign v).mp hv
      have h₁ := (inl_eq_zero_or x v).resolve_left hv
      have h₂ := (inl_eq_zero_or x' v).resolve_left hv'
      simpa [h₁, h₂] using hy v
  · by_cases hv : x.val (.inl v) = 0
    · have hv' : x'.val (.inl v) = 0 := by simpa [hv] using hsign v
      simpa [hv, hv'] using hy v
    · have hv' : x'.val (.inl v) ≠ 0 := (hsign v).mp hv
      rw [(inl_eq_zero_or x v).resolve_left hv, (inl_eq_zero_or x' v).resolve_left hv']

/-- The fibers of `proj G` are the orbits of `ι`. -/
theorem proj_eq_iff (x x' : Ztilde G) : proj G x = proj G x' ↔ x = x' ∨ x = iota G x' := by
  constructor
  · intro h
    obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero
      ((proj G x).2.1.2.trans_ne one_ne_zero)
    by_cases hs : x.val (.inl u) ≠ 0 ↔ x'.val (.inl u) ≠ 0
    · exact Or.inl (eq_of_proj_eq G h hu hs)
    · refine Or.inr (eq_of_proj_eq G (h.trans (proj_iota G x').symm) hu ?_)
      have hu' : (proj G x').val u ≠ 0 := h ▸ hu
      rw [proj_apply, add_ne_zero_iff] at hu'
      rw [iota_inl]
      have := inl_eq_zero_or x' u
      tauto
  · rintro (rfl | rfl)
    · rfl
    · exact proj_iota G x'

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem isClosed_Ztilde : IsClosed (Ztilde G) := by
  have he : Ztilde G = simplex (Signed.Label V) ∩
      ⋂ i, ⋂ j, {p | p i ≠ 0 → p j ≠ 0 → sepRel G i j} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact Iff.rfl
  rw [he]
  refine (closed_simplex _).inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  by_cases hR : sepRel G i j
  · simp [hR]
  · have he' : {p : Signed.Label V → ℝ | p i ≠ 0 → p j ≠ 0 → sepRel G i j} =
        {p | p i = 0} ∪ {p | p j = 0} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, hR, imp_false]
      tauto
    rw [he']
    exact (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply j) continuous_const)

omit [DecidableEq V] [DecidableRel G.Adj] in
instance : CompactSpace (Ztilde G) :=
  isCompact_iff_compactSpace.mp
    ((compact_simplex _).of_isClosed_subset (isClosed_Ztilde G) fun _ hp => hp.1)

/-- **Theorem 11 of arXiv:2210.11316**, second sentence: `|Z̃(G)| → |Z(G)|` is a double cover,
namely a principal `ℤˣ`-cover whose deck transformation is the involution `ι`. -/
theorem theorem_11_cover :
    letI := OrbitCover.signs (iota G) (iota_involutive G)
    IsQuotientCoveringMap (proj G) ℤˣ :=
  Geometry.principal_of_involution (proj G) (iota G) (iota_involutive G) (iota_ne)
    (proj_surjective G) (proj_eq_iff G)

end RandomInvolution
