module

public import TopComb.Arrangement.Zones.DeletionStep
public import TopComb.Arrangement.Zones.PlaneEdges

/-!
# The zone theorem for simple arrangements

Let `n` hyperplanes and one more hyperplane `G` in a space of dimension `d` be in general position.
The cells that meet `G` have at most `C_d n ^ (d - 1)` faces altogether. The proof is by induction
on `d`. In the plane there are at most `5 n` edges. For `d ≥ 3` let `t(n)` be the largest number of
`2`-faces. Deletion of a random hyperplane gives
`(n - (d - 2)) t(n) ≤ n (t(n - 1) + s(n - 1))`,
where `s(n - 1)` is the largest number of edges in dimension `d - 1`. If
`s(m) ≤ c C(m, d - 2)`, it follows that `t(n) ≤ C(n, d - 2) (1 + c (n - (d - 2)))`, and the numbers
of vertices, edges and all faces are at most constant multiples of the number of `2`-faces.

## Main results

* `AffineArrangement.IsGeneralPosition.ncard_edges_le`: the bound for the edges in dimension
  `d ≥ 2`.
* `AffineArrangement.IsGeneralPosition.two_mul_ncard_facesOfCellsMeeting_le`: **the zone theorem
  for simple arrangements**, with the constant `24 ^ d (d - 1)! / 2`.

## References

* H. Edelsbrunner, R. Seidel, M. Sharir, *On the zone theorem for hyperplane arrangements*,
  SIAM J. Comput. 22 (1993), 418–429.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 6.4.1.
-/

@[expose] public section

open Module
open scoped TopComb.SignVector Nat

namespace TopComb.AffineArrangement

/-! ### Cells -/

section Cells

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V] [Fintype ι] {f : ι → V →ᵃ[K] K} {g : V →ᵃ[K] K}
  {σ : ι → SignType}

omit [Fintype ι] [LinearOrder K] [IsStrictOrderedRing K] in
/-- A hyperplane is the image of an injective affine map from a space of dimension `d - 1` in the
same universe. -/
theorem exists_injective_range_eq_hyperplane (hg : g.linear ≠ 0) :
    ∃ ρ : (hyperplane g).direction →ᵃ[K] V, Function.Injective ρ ∧
      Set.range ρ = hyperplane g ∧ finrank K (hyperplane g).direction + 1 = finrank K V := by
  obtain ⟨v, hv⟩ : ∃ v, g.linear v ≠ 0 := by
    by_contra! h
    exact hg (LinearMap.ext h)
  have h1 : (0 : V) + (-(g 0) / g.linear v) • v ∈ hyperplane g := by
    rw [mem_hyperplane, map_add_smul, div_mul_cancel₀ _ hv, add_neg_cancel]
  obtain ⟨ρ, h2, h3⟩ := exists_injective_range_eq (W := (hyperplane g).direction)
    ⟨_, h1⟩ rfl
  refine ⟨ρ, h2, h3, ?_⟩
  have h4 := finrank_direction_inf_hyperplane (E := ⊤) (g := g)
    ((AffineSubspace.mem_inf_iff _ _ _).2 ⟨AffineSubspace.mem_top K V _, h1⟩) fun h => hv (by
      have h5 := mem_hyperplane.1 (h (AffineSubspace.mem_top K V v))
      have h6 := mem_hyperplane.1 (h (AffineSubspace.mem_top K V 0))
      have h7 := linear_sub g v 0
      rwa [sub_zero, h5, h6, sub_zero] at h7)
  rwa [top_inf_eq, AffineSubspace.direction_top, finrank_top] at h4

/-- **The number of the cells that meet a hyperplane**: at most `∑_{j ≤ d - 1} C(n, j)` cells of an
arrangement of `n` hyperplanes in dimension `d` have a point in common with a given hyperplane. -/
theorem ncard_cellsMeeting_le (f : ι → V →ᵃ[K] K) (hg : g.linear ≠ 0) :
    (cellsMeeting f (hyperplane g)).ncard ≤
      ∑ j ∈ Finset.range (finrank K V), (Fintype.card ι).choose j := by
  obtain ⟨ρ, -, h1, h2⟩ := exists_injective_range_eq_hyperplane hg
  rw [← h1, cellsMeeting_eq_regions_restrict, ← h2]
  have h3 := ncard_faces_dim_le (restrict f ρ) (le_refl (finrank K (hyperplane g).direction))
  rw [Nat.sub_self, Nat.choose_zero_right, one_mul, Nat.sub_zero] at h3
  refine (Set.ncard_le_ncard (fun σ hσ => ?_) (Set.toFinite _)).trans h3
  obtain ⟨h4, h5⟩ := mem_regions_iff.1 hσ
  refine ⟨h4, ?_⟩
  have h6 : (Finset.univ.filter fun i => σ i = 0) = ∅ := by
    ext i
    simpa using h5 i
  rw [faceDim, faceSpan, h6, flat_empty, AffineSubspace.direction_top, finrank_top]

end Cells

namespace IsGeneralPosition

universe u v

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The faces of dimension `k` of the cells of the arrangement `F (some i)` that meet the hyperplane
`F none = 0`. -/
private def zoneFaces {ι : Type u} {V : Type v} [AddCommGroup V] [Module K V] [Fintype ι]
    (F : Option ι → V →ᵃ[K] K) (k : ℕ) : Set (ι → SignType) :=
  {σ ∈ facesOfCellsMeeting (fun i => F (some i)) (hyperplane (F none)) |
    faceDim (fun i => F (some i)) σ = k}

section

variable {ι : Type u} {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype ι] {F : Option ι → V →ᵃ[K] K}

omit [FiniteDimensional K V] in
/-- At most one `k`-face for `n = d - k` hyperplanes, none for fewer hyperplanes. -/
private theorem ncard_zoneFaces_le_choose (hF : IsGeneralPosition F) {k e : ℕ}
    (hd : finrank K V = k + e) (hn : Fintype.card ι ≤ e) :
    (zoneFaces F k).ncard ≤ (Fintype.card ι).choose e := by
  have h1 := hF.comp_some.ncard_faces_dim (k := k) (by omega)
  have h2 : (zoneFaces F k).ncard ≤
      {σ ∈ faces (fun i => F (some i)) | faceDim (fun i => F (some i)) σ = k}.ncard :=
    Set.ncard_le_ncard (fun σ hσ => ⟨hσ.1.1, hσ.2⟩) (Set.toFinite _)
  rw [h1, show finrank K V - k = e by omega, Nat.sub_eq_zero_of_le hn, Finset.sum_range_succ',
    Finset.sum_eq_zero fun j _ => Nat.choose_zero_succ _, Nat.choose_zero_right, zero_add,
    mul_one] at h2
  exact h2

/-- One step of the recurrence for the numbers of `(k + 1)`-faces. -/
private theorem sub_mul_ncard_zoneFaces_le [DecidableEq ι] (hF : IsGeneralPosition F) {k e T s : ℕ}
    (hd : finrank K V = k + 1 + e)
    (hT : ∀ i, (zoneFaces (fun o : Option {j // j ≠ i} => F (o.map Subtype.val)) (k + 1)).ncard ≤ T)
    (hs : ∀ (ι' : Type u) [Fintype ι'] (V' : Type v) [AddCommGroup V'] [Module K V']
      [FiniteDimensional K V'] (F' : Option ι' → V' →ᵃ[K] K), finrank K V' = k + e →
        Fintype.card ι' + 1 = Fintype.card ι → IsGeneralPosition F' →
          (zoneFaces F' k).ncard ≤ s) :
    Fintype.card ι * (zoneFaces F (k + 1)).ncard ≤
      Fintype.card ι * (T + s) + e * (zoneFaces F (k + 1)).ncard := by
  have hd1 : 1 ≤ finrank K V := by omega
  have h0 : ∀ σ ∈ zoneFaces F (k + 1), σ ∈ faces (fun i => F (some i)) ∧
      faceDim (fun i => F (some i)) σ = k + 1 := fun σ hσ => ⟨hσ.1.1, hσ.2⟩
  rw [← hF.comp_some.sum_ncard_faces_not_mem hd h0]
  refine Nat.add_le_add_right ?_ _
  rw [← smul_eq_mul (Fintype.card ι), ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : (F (some i)).linear ≠ 0 := by
    have h1 := hF.linearIndepOn (t := {some i}) (by simpa using hd1)
    rw [Finset.coe_singleton] at h1
    exact (linearIndepOn_singleton_iff K (v := fun o => (F o).linear)).1 h1
  obtain ⟨ρ, h1, h2, h3⟩ := exists_injective_range_eq_hyperplane hi
  refine (hF.ncard_faces_not_mem_le hd1 i h1 h2 k).trans (Nat.add_le_add (hT i) ?_)
  refine hs _ _ (fun o : Option {j // j ≠ i} => (F (o.map Subtype.val)).comp ρ) (by omega) ?_
    (hF.comp_map_val_restrict hd1 i h1 h2)
  have h4 := Fintype.card_subtype_compl fun j => j = i
  rw [Fintype.card_subtype_eq] at h4
  have h5 := Fintype.card_pos_iff.2 ⟨i⟩
  change Fintype.card {j // ¬j = i} + 1 = _
  omega

end

/-- The solution of the recurrence. -/
private theorem ncard_zoneFaces_le_of_forall {k e c : ℕ}
    (hs : ∀ (ι : Type u) [Fintype ι] (V : Type v) [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (F : Option ι → V →ᵃ[K] K), finrank K V = k + e →
        IsGeneralPosition F → (zoneFaces F k).ncard ≤ c * (Fintype.card ι).choose e) (n : ℕ) :
    ∀ (ι : Type u) [Fintype ι] (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (F : Option ι → V →ᵃ[K] K), finrank K V = k + 1 + e → Fintype.card ι = n →
        IsGeneralPosition F → (zoneFaces F (k + 1)).ncard ≤ n.choose e * (1 + c * (n - e)) := by
  classical
  induction n with
  | zero =>
    intro ι _ V _ _ _ F hd hn hF
    have h := hF.ncard_zoneFaces_le_choose hd (by omega)
    rw [hn] at h
    exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
  | succ n ih =>
    intro ι _ V _ _ _ F hd hn hF
    rcases le_or_gt (n + 1) e with hne | hne
    · have h := hF.ncard_zoneFaces_le_choose hd (by omega)
      rw [hn] at h
      exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hcard : ∀ i : ι, Fintype.card {j // j ≠ i} = n := fun i => by
      have h4 := Fintype.card_subtype_compl fun j => j = i
      rw [Fintype.card_subtype_eq] at h4
      change Fintype.card {j // ¬j = i} = _
      omega
    have h1 := hF.sub_mul_ncard_zoneFaces_le hd (T := n.choose e * (1 + c * (n - e)))
      (s := c * n.choose e) (fun i => ih _ _ _ hd (hcard i) (hF.comp_map_val i))
      fun ι' _ V' _ _ _ F' hd' hn' hF' => by
        have h2 := hs ι' V' F' hd' hF'
        rwa [show Fintype.card ι' = n by omega] at h2
    rw [hn] at h1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hne)
    have h2 : (e + m).choose e * (e + m + 1) = (e + m + 1).choose e * (m + 1) := by
      have := Nat.choose_mul_succ_eq (e + m) e
      rwa [show e + m + 1 - e = m + 1 by omega] at this
    rw [show e + m - e = m by omega] at h1
    rw [show e + m + 1 - e = m + 1 by omega]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < m + 1 by omega)
    have h3 : (m + 1) * (zoneFaces F (k + 1)).ncard ≤
        (e + m + 1) * ((e + m).choose e * (1 + c * m) + c * (e + m).choose e) := by
      have h4 : (e + m + 1) * (zoneFaces F (k + 1)).ncard =
          (m + 1) * (zoneFaces F (k + 1)).ncard + e * (zoneFaces F (k + 1)).ncard := by ring
      omega
    refine h3.trans (le_of_eq ?_)
    calc _ = (e + m).choose e * (e + m + 1) * (1 + c * (m + 1)) := by ring
      _ = _ := by rw [h2]; ring

/-- The bound for the vertices in terms of the bound for the edges in dimension one less. -/
private theorem ncard_zoneFaces_zero_le {e c : ℕ} (hc : 1 ≤ c)
    (hs : ∀ (ι : Type u) [Fintype ι] (V : Type v) [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (F : Option ι → V →ᵃ[K] K), finrank K V = e + 2 →
        IsGeneralPosition F → (zoneFaces F 1).ncard ≤ c * (Fintype.card ι).choose (e + 1))
    {ι : Type u} [Fintype ι] {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {F : Option ι → V →ᵃ[K] K} (hd : finrank K V = e + 3) (hF : IsGeneralPosition F)
    (hn : e + 2 ≤ Fintype.card ι) :
    (zoneFaces F 0).ncard ≤ 4 * (e + 2) * c * (Fintype.card ι).choose (e + 2) := by
  have h1 := ncard_zoneFaces_le_of_forall (K := K) (k := 1) (e := e + 1) (c := c)
    (fun ι _ V _ _ _ F hd hF => hs ι V F (by omega) hF) _ ι V F (by omega) rfl hF
  have h2 := hF.comp_some.ncard_vertices_facesOfCellsMeeting_le
    (hyperplane (F none)) (k := 2) (by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have h3 := Nat.choose_succ_right_eq (Fintype.card ι) (e + 1)
  rw [show Fintype.card ι - (e + 1) = m + 1 by omega] at h1 h3
  calc (zoneFaces F 0).ncard ≤ 2 * (zoneFaces F 2).ncard := h2
    _ ≤ 2 * ((Fintype.card ι).choose (e + 1) * (1 + c * (m + 1))) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 * ((Fintype.card ι).choose (e + 1) * (2 * c * (m + 1))) := by
        gcongr
        nlinarith [Nat.mul_le_mul hc (Nat.succ_pos m)]
    _ = 4 * c * ((Fintype.card ι).choose (e + 1) * (m + 1)) := by ring
    _ = 4 * c * ((Fintype.card ι).choose (e + 2) * (e + 2)) := by rw [← h3]
    _ = _ := by ring

private theorem ncard_zoneFaces_one_le (e : ℕ) :
    ∀ (ι : Type u) [Fintype ι] (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (F : Option ι → V →ᵃ[K] K), finrank K V = e + 2 → IsGeneralPosition F →
        (zoneFaces F 1).ncard ≤
          3 * 8 ^ e * (e + 2)! * (e + 1)! * (Fintype.card ι).choose (e + 1) := by
  induction e with
  | zero =>
    intro ι _ V _ _ _ F hd hF
    refine (hF.ncard_edges_facesOfCellsMeeting_le (by omega)).trans ?_
    rw [Nat.choose_one_right]
    exact Nat.mul_le_mul_right _ (by decide)
  | succ e ih =>
    intro ι _ V _ _ _ F hd hF
    have hc : 1 ≤ 3 * 8 ^ (e + 1) * (e + 3)! * (e + 2)! := Nat.succ_le_of_lt (by positivity)
    rcases le_or_gt (e + 3) (Fintype.card ι) with hn | hn
    · have h1 := ncard_zoneFaces_zero_le (Nat.succ_le_of_lt (by positivity)) ih
        (F := F) (by omega) hF (by omega)
      have h2 := hF.comp_some.ncard_edges_facesOfCellsMeeting_le_mul (by omega)
        (hyperplane (F none))
      rw [hd] at h2
      refine h2.trans ((Nat.mul_le_mul_left _ h1).trans (le_of_eq ?_))
      rw [show e + 1 + 2 = (e + 2) + 1 by omega, Nat.factorial_succ (e + 2),
        show e + 1 + 1 = (e + 1) + 1 by omega, Nat.factorial_succ (e + 1)]
      ring
    · exact (hF.ncard_zoneFaces_le_choose (k := 1) (e := e + 2) (by omega) (by omega)).trans
        (Nat.le_mul_of_pos_left _ hc)

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι]
  {F : Option ι → V →ᵃ[K] K}

/-- **The edges of the cells that meet a hyperplane**: if `n` hyperplanes and the hyperplane
`F none = 0` in dimension `d = e + 2` are in general position, then the cells that meet
`F none = 0` have at most `3 · 8 ^ (d - 2) d! (d - 1)! C(n, d - 1)` edges altogether. -/
theorem ncard_edges_le (hF : IsGeneralPosition F) {e : ℕ} (hd : finrank K V = e + 2) :
    {σ ∈ facesOfCellsMeeting (fun i => F (some i)) (hyperplane (F none)) |
      faceDim (fun i => F (some i)) σ = 1}.ncard ≤
        3 * 8 ^ e * (e + 2)! * (e + 1)! * (Fintype.card ι).choose (e + 1) :=
  ncard_zoneFaces_one_le e ι V F hd hF

/-- **The zone theorem for simple arrangements**: if `n ≥ 1` hyperplanes and the hyperplane
`F none = 0` in dimension `d ≥ 1` are in general position, then the cells that meet `F none = 0`
have at most `24 ^ d (d - 1)! n ^ (d - 1) / 2` faces altogether, of all dimensions. -/
theorem two_mul_ncard_facesOfCellsMeeting_le (hF : IsGeneralPosition F) {m : ℕ}
    (hd : finrank K V = m + 1) (hn : 0 < Fintype.card ι) :
    2 * (facesOfCellsMeeting (fun i => F (some i)) (hyperplane (F none))).ncard ≤
      24 ^ (m + 1) * m ! * Fintype.card ι ^ m := by
  classical
  rcases le_or_gt (finrank K V) (Fintype.card ι) with h | h
  swap
  · -- fewer than `d` hyperplanes have at most `3 ^ n` faces
    have h2 : (Set.univ : Set (ι → SignType)).ncard = 3 ^ Fintype.card ι := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun]
      rfl
    calc _ ≤ 2 * 3 ^ Fintype.card ι := by
          rw [← h2]
          exact Nat.mul_le_mul_left _ (Set.ncard_le_ncard (Set.subset_univ _))
      _ ≤ 24 * 24 ^ m := Nat.mul_le_mul (by norm_num)
          ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans
            (Nat.pow_le_pow_left (by norm_num) m))
      _ ≤ 24 * 24 ^ m * (m ! * Fintype.card ι ^ m) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have h1 := hF.comp_some.ncard_facesOfCellsMeeting_le_mul h (hyperplane (F none))
  -- the number of vertices
  have h2 : (zoneFaces F 0).ncard ≤ 4 * 8 ^ m * m ! * Fintype.card ι ^ m := by
    match m, hd with
    | 0, hd =>
      have h3 := hF.comp_some.ncard_vertices_facesOfCellsMeeting_le
        (hyperplane (F none)) (k := 1) (by omega)
      have h4 : (F none).linear ≠ 0 := by
        have h5 := hF.linearIndepOn (t := {none}) (by simp [hd])
        rw [Finset.coe_singleton] at h5
        exact (linearIndepOn_singleton_iff K (v := fun o => (F o).linear)).1 h5
      have h5 := ncard_cellsMeeting_le (fun i => F (some i)) h4
      rw [hd, Finset.sum_range_one, Nat.choose_zero_right] at h5
      have h6 : zoneFaces F 1 ⊆ cellsMeeting (fun i => F (some i)) (hyperplane (F none)) := by
        rintro σ ⟨⟨h6, τ, hτ, h7⟩, h8⟩
        have h9 := hF.comp_some.faceDim_add_card h6
        rw [h8, hd, zero_add, Nat.add_eq_left, Finset.card_eq_zero] at h9
        rwa [show σ = τ from funext fun i => h7 i fun h10 => by
          have := Finset.ext_iff.1 h9 i
          simp [h10] at this]
      have h7 := Set.ncard_le_ncard h6 (Set.toFinite _)
      change (zoneFaces F 0).ncard ≤ 2 * (zoneFaces F 1).ncard at h3
      simp only [pow_zero, Nat.factorial_zero, mul_one]
      omega
    | 1, hd =>
      have h3 := hF.comp_some.ncard_vertices_facesOfCellsMeeting_le
        (hyperplane (F none)) (k := 1) (by omega)
      have h4 := hF.ncard_edges_facesOfCellsMeeting_le hd
      change (zoneFaces F 0).ncard ≤ 2 * (zoneFaces F 1).ncard at h3
      change (zoneFaces F 1).ncard ≤ _ at h4
      simp only [pow_one, Nat.factorial_one, mul_one]
      omega
    | e + 2, hd =>
      have h3 := ncard_zoneFaces_zero_le (K := K) (Nat.succ_le_of_lt (by positivity))
        (ncard_zoneFaces_one_le e) hd hF (by omega)
      have h4 : (e + 2)! * (Fintype.card ι).choose (e + 2) ≤ Fintype.card ι ^ (e + 2) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow _ _
      refine h3.trans ?_
      calc _ = 12 * 8 ^ e * (e + 2)! * ((e + 2)! * (Fintype.card ι).choose (e + 2)) := by
            rw [Nat.factorial_succ (e + 1)]
            ring
        _ ≤ 12 * 8 ^ e * (e + 2)! * Fintype.card ι ^ (e + 2) := Nat.mul_le_mul_left _ h4
        _ ≤ 256 * 8 ^ e * (e + 2)! * Fintype.card ι ^ (e + 2) := by gcongr; norm_num
        _ = _ := by ring
  rw [hd] at h1
  calc _ ≤ 2 * (3 ^ (m + 1) * (4 * 8 ^ m * m ! * Fintype.card ι ^ m)) :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h2))
    _ = 3 ^ (m + 1) * 8 ^ (m + 1) * m ! * Fintype.card ι ^ m := by ring
    _ = _ := by norm_num [← mul_pow]

end IsGeneralPosition

end TopComb.AffineArrangement
