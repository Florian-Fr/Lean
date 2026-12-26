module

public import TopComb.Simplicial.ChainMapModTwo

/-!
# Cycles modulo two and the contraction of an edge

Chains are the set-indexed chains `Finset V →₀ ZMod 2` of `TopComb.SetChain`, with the boundary
operator `bd (ZMod 2)`.

* `TopComb.Rigidity.IsMinimalChain d c`: `c` is a *minimal cycle* on faces with `d` vertices: it is
  a nonzero cycle, and no other nonzero cycle is supported on faces of `c`.
* `TopComb.Rigidity.mem_span_isMinimalChain`: every cycle is a sum of minimal cycles that are
  supported on its faces.
* `TopComb.Rigidity.contractVertex u v`: the vertex map that sends `u` to `v`; `pushTwo` of this map
  contracts the edge `uv` and removes the faces that contain both vertices.
* `TopComb.Rigidity.edgeHomotopy u v`: the chain homotopy that sends a face `s` with `u ∈ s`,
  `v ∉ s` to `s ∪ {v}`; `TopComb.Rigidity.bd_edgeHomotopy_add` is the formula
  `∂ η c + η ∂ c = c + f# c`.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Rigidity

variable {V : Type*} [LinearOrder V]

/-! ### Minimal cycles -/

/-- A **minimal cycle** modulo two on faces with `d` vertices: a nonzero cycle `c` such that `c` is
the only nonzero cycle that is supported on faces of `c`. -/
structure IsMinimalChain (d : ℕ) (c : Finset V →₀ ZMod 2) : Prop where
  ne_zero : c ≠ 0
  card_eq : ∀ s ∈ c.support, s.card = d
  bd_eq_zero : bd (ZMod 2) c = 0
  eq_of_subset : ∀ z : Finset V →₀ ZMod 2, z ≠ 0 → z.support ⊆ c.support → bd (ZMod 2) z = 0 → z = c

omit [LinearOrder V] in
theorem add_self_chain (c : Finset V →₀ ZMod 2) : c + c = 0 := by
  ext s
  exact CharTwo.add_self_eq_zero _

omit [LinearOrder V] in
theorem apply_eq_one {c : Finset V →₀ ZMod 2} {s : Finset V} (h : s ∈ c.support) : c s = 1 := by
  have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact this _ (Finsupp.mem_support_iff.mp h)

/-- Every cycle modulo two is a sum of minimal cycles that are supported on its faces. -/
theorem mem_span_isMinimalChain {d : ℕ} (c : Finset V →₀ ZMod 2) (hd : ∀ s ∈ c.support, s.card = d)
    (hc : bd (ZMod 2) c = 0) :
    c ∈ Submodule.span (ZMod 2) {z | IsMinimalChain d z ∧ z.support ⊆ c.support} := by
  classical
  induction hn : c.support.card using Nat.strong_induction_on generalizing c with | _ n ih => ?_
  subst hn
  by_cases h0 : c = 0
  · rw [h0]
    exact zero_mem _
  by_cases hmin : ∀ z : Finset V →₀ ZMod 2, z ≠ 0 → z.support ⊆ c.support →
      bd (ZMod 2) z = 0 → z = c
  · exact Submodule.subset_span ⟨⟨h0, hd, hc, hmin⟩, subset_rfl⟩
  push Not at hmin
  obtain ⟨z, hz0, hzc, hbz, hne⟩ := hmin
  have hcz : (c + z).support ⊆ c.support :=
    Finsupp.support_add.trans (Finset.union_subset subset_rfl hzc)
  have hlt1 : z.support ⊂ c.support := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hzc, fun h => hne (Finsupp.ext fun s => ?_)⟩
    by_cases hs : s ∈ z.support
    · rw [apply_eq_one hs, apply_eq_one (h ▸ hs)]
    · rw [Finsupp.notMem_support_iff.mp hs, Finsupp.notMem_support_iff.mp (h ▸ hs)]
  have hlt2 : (c + z).support ⊂ c.support := by
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hz0
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hcz, fun h => ?_⟩
    have := h ▸ hzc hs
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, apply_eq_one hs, apply_eq_one (hzc hs)] at this
    exact this rfl
  have h1 := ih _ (Finset.card_lt_card hlt1) z (fun s hs => hd s (hzc hs)) hbz rfl
  have h2 := ih _ (Finset.card_lt_card hlt2) (c + z) (fun s hs => hd s (hcz hs))
    (by rw [map_add, hc, hbz, add_zero]) rfl
  have h3 : c + z + z = c := by rw [add_assoc, add_self_chain, add_zero]
  have h5 : ∀ x : Finset V →₀ ZMod 2, x.support ⊆ c.support →
      Submodule.span (ZMod 2) {z | IsMinimalChain d z ∧ z.support ⊆ x.support} ≤
        Submodule.span (ZMod 2) {z | IsMinimalChain d z ∧ z.support ⊆ c.support} := fun x hx =>
    Submodule.span_mono fun w hw => ⟨hw.1, hw.2.trans hx⟩
  have h4 := add_mem (h5 _ hcz h2) (h5 _ hzc h1)
  rwa [h3] at h4

/-! ### The support of the boundary -/

theorem exists_of_mem_support_bd {c : Finset V →₀ ZMod 2} {r : Finset V}
    (h : r ∈ (bd (ZMod 2) c).support) : ∃ s ∈ c.support, ∃ w ∈ s, s.erase w = r := by
  rw [Finsupp.mem_support_iff, bd, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply] at h
  obtain ⟨s, hs, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.smul_apply, bdFace_apply, smul_eq_mul] at h
  obtain ⟨w, hw, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  exact ⟨s, hs, w, hw, by
    by_contra h'
    exact h (ite_eq_right h')⟩

/-- In a cycle modulo two a face of codimension one of a face `s` lies in a further face. -/
theorem exists_ne_of_bd_eq_zero {c : Finset V →₀ ZMod 2} (hc : bd (ZMod 2) c = 0) {s : Finset V}
    (hs : s ∈ c.support) {w : V} (hw : w ∈ s) :
    ∃ s' ∈ c.support, s' ≠ s ∧ ∃ w' ∈ s', s'.erase w' = s.erase w := by
  by_contra hcon
  push Not at hcon
  have h : bd (ZMod 2) c (s.erase w) = 0 := by rw [hc]; rfl
  rw [bd, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single s] at h
  · rw [Finsupp.smul_apply, bdFace_apply, apply_eq_one hs, one_smul, Finset.sum_eq_single w] at h
    · rw [ite_eq_left rfl, sgn_zmodTwo] at h
      exact one_ne_zero h
    · intro v _ hvw
      refine ite_eq_right fun h' => hvw ?_
      by_contra hvw'
      have : w ∈ s.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvw', hw⟩
      rw [h'] at this
      exact Finset.notMem_erase w s this
    · exact fun h' => absurd hw h'
  · intro s' hs' hne
    rw [Finsupp.smul_apply, bdFace_apply, Finset.sum_eq_zero, smul_zero]
    exact fun w' hw' => ite_eq_right (hcon s' hs' hne w' hw')
  · exact fun h' => absurd hs h'

/-! ### The contraction of an edge -/

variable {u v : V}

/-- The vertex map that sends `u` to `v` and fixes the other vertices. -/
def contractVertex (u v x : V) : V := if x = u then v else x

theorem contractVertex_self : contractVertex u v u = v := ite_eq_left rfl

theorem contractVertex_of_ne {x : V} (h : x ≠ u) : contractVertex u v x = x := ite_eq_right h

theorem image_contractVertex_of_notMem {s : Finset V} (hu : u ∉ s) :
    s.image (contractVertex u v) = s := by
  have : s.image (contractVertex u v) = s.image id :=
    Finset.image_congr fun x hx => contractVertex_of_ne (ne_of_mem_of_not_mem hx hu)
  rw [this, Finset.image_id]

theorem image_contractVertex_of_mem {s : Finset V} (hu : u ∈ s) :
    s.image (contractVertex u v) = insert v (s.erase u) := by
  conv_lhs => rw [← Finset.insert_erase hu]
  rw [Finset.image_insert, contractVertex_self,
    image_contractVertex_of_notMem (Finset.notMem_erase u s)]

theorem injOn_contractVertex_iff (huv : u ≠ v) {s : Finset V} :
    Set.InjOn (contractVertex u v) s ↔ ¬ (u ∈ s ∧ v ∈ s) := by
  constructor
  · rintro h ⟨hu, hv⟩
    exact huv (h hu hv (by rw [contractVertex_self, contractVertex_of_ne huv.symm]))
  · intro h x hx y hy hxy
    unfold contractVertex at hxy
    split_ifs at hxy with h1 h2 h2
    · rw [h1, h2]
    · exact absurd ⟨h1 ▸ hx, hxy ▸ hy⟩ h
    · exact absurd ⟨h2 ▸ hy, hxy ▸ hx⟩ h
    · exact hxy

theorem pushFace_contractVertex_of_notMem {s : Finset V} (hu : u ∉ s) :
    pushFace (contractVertex u v) s = single s 1 := by
  have hinj : Set.InjOn (contractVertex u v) (s : Set V) := by
    intro x hx y hy hxy
    rwa [contractVertex_of_ne (ne_of_mem_of_not_mem hx hu),
      contractVertex_of_ne (ne_of_mem_of_not_mem hy hu)] at hxy
  rw [pushFace_of_injOn hinj, image_contractVertex_of_notMem hu]

theorem pushFace_contractVertex_of_mem (huv : u ≠ v) {s : Finset V} (hu : u ∈ s) (hv : v ∉ s) :
    pushFace (contractVertex u v) s = single (insert v (s.erase u)) 1 := by
  rw [pushFace_of_injOn ((injOn_contractVertex_iff huv).mpr fun h => hv h.2),
    image_contractVertex_of_mem hu]

theorem pushFace_contractVertex_of_mem_of_mem (huv : u ≠ v) {s : Finset V} (hu : u ∈ s)
    (hv : v ∈ s) : pushFace (contractVertex u v) s = 0 :=
  pushFace_of_not_injOn fun h => (injOn_contractVertex_iff huv).mp h ⟨hu, hv⟩

/-- The contraction fixes the chains whose faces do not contain `u`. -/
theorem pushTwo_contractVertex_eq_self {c : Finset V →₀ ZMod 2} (h : ∀ s ∈ c.support, u ∉ s) :
    pushTwo (contractVertex u v) c = c := by
  conv_rhs => rw [← Finsupp.sum_single c]
  rw [pushTwo, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun s hs => ?_
  rw [pushFace_contractVertex_of_notMem (h s hs), Finsupp.smul_single, smul_eq_mul, mul_one]

theorem exists_of_mem_support_pushTwo {f : V → V} {c : Finset V →₀ ZMod 2} {t : Finset V}
    (h : t ∈ (pushTwo f c).support) : ∃ s ∈ c.support, s.image f = t ∧ s.card = t.card := by
  rw [Finsupp.mem_support_iff, pushTwo_apply] at h
  obtain ⟨s, hs, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩

/-- The faces of a contracted chain do not contain `u`. -/
theorem notMem_of_mem_support_pushTwo (huv : u ≠ v) {c : Finset V →₀ ZMod 2} {t : Finset V}
    (h : t ∈ (pushTwo (contractVertex u v) c).support) : u ∉ t := by
  obtain ⟨s, -, rfl, -⟩ := exists_of_mem_support_pushTwo h
  rw [Finset.mem_image]
  rintro ⟨x, -, hx⟩
  by_cases hxu : x = u
  · rw [hxu, contractVertex_self] at hx
    exact huv hx.symm
  · rw [contractVertex_of_ne hxu] at hx
    exact hxu hx

/-- If the contraction of `c` is zero, the faces of `c` that contain `u` but not `v` occur in pairs
with the faces that contain `v` instead of `u`. -/
theorem insert_erase_mem_support (huv : u ≠ v) {c : Finset V →₀ ZMod 2}
    (hc : pushTwo (contractVertex u v) c = 0) {s : Finset V} (hs : s ∈ c.support) (hu : u ∈ s)
    (hv : v ∉ s) : insert v (s.erase u) ∈ c.support := by
  by_contra hcon
  have hcard : (insert v (s.erase u)).card = s.card := by
    rw [Finset.card_insert_of_notMem fun h => hv (Finset.mem_of_mem_erase h),
      Finset.card_erase_add_one hu]
  have h : pushTwo (contractVertex u v) c (insert v (s.erase u)) = 0 := by rw [hc]; rfl
  rw [pushTwo_apply, Finset.sum_eq_single s] at h
  · exact Finsupp.mem_support_iff.mp hs h
  · intro t ht hts
    obtain ⟨htc, him, -⟩ := Finset.mem_filter.mp ht
    exfalso
    by_cases hut : u ∈ t
    · rw [image_contractVertex_of_mem hut] at him
      have hvt : v ∉ t := fun hvt => by
        have hcard' := (Finset.mem_filter.mp ht).2.2
        rw [← him, Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvt⟩),
          Finset.card_erase_of_mem hut] at hcard'
        have := Finset.card_pos.mpr ⟨u, hut⟩
        omega
      have h1 := congrArg (fun r => insert u (r.erase v)) him
      simp only [Finset.erase_insert fun h => hvt (Finset.mem_of_mem_erase h),
        Finset.erase_insert fun h => hv (Finset.mem_of_mem_erase h), Finset.insert_erase hut,
        Finset.insert_erase hu] at h1
      exact hts h1
    · rw [image_contractVertex_of_notMem hut] at him
      exact hcon (him ▸ htc)
  · intro h'
    exact absurd (Finset.mem_filter.mpr ⟨hs, image_contractVertex_of_mem hu, hcard.symm⟩) h'

/-! ### The chain homotopy -/

/-- The value of the chain homotopy at a face: `s ∪ {v}` if `u ∈ s` and `v ∉ s`, and `0` otherwise.
-/
def edgeHomotopyFace (u v : V) (s : Finset V) : Finset V →₀ ZMod 2 :=
  if u ∈ s ∧ v ∉ s then single (insert v s) 1 else 0

/-- The chain homotopy between the identity and the contraction of the edge `uv`. -/
def edgeHomotopy (u v : V) : (Finset V →₀ ZMod 2) →ₗ[ZMod 2] (Finset V →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) (edgeHomotopyFace u v)

theorem edgeHomotopy_single (s : Finset V) (a : ZMod 2) :
    edgeHomotopy u v (single s a) = a • edgeHomotopyFace u v s := by
  simp [edgeHomotopy]

theorem edgeHomotopyFace_of {s : Finset V} (hu : u ∈ s) (hv : v ∉ s) :
    edgeHomotopyFace u v s = single (insert v s) 1 := ite_eq_left ⟨hu, hv⟩

theorem edgeHomotopyFace_eq_zero {s : Finset V} (h : ¬ (u ∈ s ∧ v ∉ s)) :
    edgeHomotopyFace u v s = 0 := ite_eq_right h

theorem exists_of_mem_support_edgeHomotopy {c : Finset V →₀ ZMod 2} {t : Finset V}
    (h : t ∈ (edgeHomotopy u v c).support) : ∃ s ∈ c.support, u ∈ s ∧ v ∉ s ∧ t = insert v s := by
  rw [Finsupp.mem_support_iff, edgeHomotopy, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply] at h
  obtain ⟨s, hs, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.smul_apply, smul_eq_mul] at h
  have h' := right_ne_zero_of_mul h
  by_cases huv : u ∈ s ∧ v ∉ s
  · rw [edgeHomotopyFace_of huv.1 huv.2, Finsupp.single_apply] at h'
    refine ⟨s, hs, huv.1, huv.2, ?_⟩
    by_contra hne
    exact h' (ite_eq_right (Ne.symm hne))
  · rw [edgeHomotopyFace_eq_zero huv] at h'
    exact absurd rfl h'

/-- The contraction vanishes on the image of the chain homotopy. -/
theorem pushTwo_edgeHomotopy (huv : u ≠ v) (c : Finset V →₀ ZMod 2) :
    pushTwo (contractVertex u v) (edgeHomotopy u v c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single s a =>
    rw [edgeHomotopy_single, map_smul]
    by_cases h : u ∈ s ∧ v ∉ s
    · rw [edgeHomotopyFace_of h.1 h.2, pushTwo_single, pushFace_contractVertex_of_mem_of_mem huv
        (Finset.mem_insert_of_mem h.1) (Finset.mem_insert_self v s), smul_zero, smul_zero]
    · rw [edgeHomotopyFace_eq_zero h, map_zero, smul_zero]

/-- **The homotopy formula** `∂ η c + η ∂ c = c + f# c` for the contraction `f` of the edge `uv`. -/
theorem bd_edgeHomotopy_add (huv : u ≠ v) (c : Finset V →₀ ZMod 2) :
    bd (ZMod 2) (edgeHomotopy u v c) + edgeHomotopy u v (bd (ZMod 2) c) =
      c + pushTwo (contractVertex u v) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    rw [add_add_add_comm, ha, hb, add_add_add_comm]
  | single s a =>
    rw [edgeHomotopy_single, map_smul, bd_single, map_smul, pushTwo_single, ← smul_add,
      ← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, smul_eq_mul, mul_one, ← smul_add]
    congr 1
    rw [bdFace_zmodTwo, map_sum]
    simp only [edgeHomotopy_single, one_smul]
    by_cases hu : u ∈ s
    swap
    · -- `u ∉ s`
      rw [edgeHomotopyFace_eq_zero fun h => hu h.1, map_zero, zero_add,
        pushFace_contractVertex_of_notMem hu, add_self_chain]
      exact Finset.sum_eq_zero fun x _ => edgeHomotopyFace_eq_zero fun h =>
        hu (Finset.mem_of_mem_erase h.1)
    by_cases hv : v ∈ s
    · -- `u, v ∈ s`
      rw [edgeHomotopyFace_eq_zero fun h => h.2 hv, map_zero, zero_add,
        pushFace_contractVertex_of_mem_of_mem huv hu hv, add_zero, Finset.sum_eq_single v]
      · rw [edgeHomotopyFace_of (Finset.mem_erase.mpr ⟨huv, hu⟩) (Finset.notMem_erase v s),
          Finset.insert_erase hv]
      · exact fun x _ hxv => edgeHomotopyFace_eq_zero fun h =>
          h.2 (Finset.mem_erase.mpr ⟨Ne.symm hxv, hv⟩)
      · exact fun h => absurd hv h
    · -- `u ∈ s`, `v ∉ s`
      rw [edgeHomotopyFace_of hu hv, bd_single_one, bdFace_zmodTwo, Finset.sum_insert hv,
        Finset.erase_insert hv, add_assoc, pushFace_contractVertex_of_mem huv hu hv]
      congr 1
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single u]
      · rw [edgeHomotopyFace_eq_zero fun h => Finset.notMem_erase u s h.1, add_zero,
          Finset.erase_insert_of_ne huv.symm]
      · intro x hx hxu
        have hxv : v ≠ x := fun h => hv (h ▸ hx)
        rw [edgeHomotopyFace_of (Finset.mem_erase.mpr ⟨Ne.symm hxu, hu⟩)
          fun h => hv (Finset.mem_of_mem_erase h), Finset.erase_insert_of_ne hxv, add_self_chain]
      · exact fun h => absurd hu h

end TopComb.Rigidity
