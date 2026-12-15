module

public import NerveArcs.Automorphisms
public import TopComb.Simplicial.OrientedChains
public import NerveArcs.Models

/-!
# Minimal generators of the even-dimensional homology

Section 6 of arXiv:1410.4336. For `k/n = l/(l+1)` (so `l (n - k) = k` and `(l + 1)(n - k) = n`)
the oriented `(2l+1)`-simplex `Δ = [0, 1, n-k, n-k+1, …, l(n-k), l(n-k)+1]` is a minimal non-face of
`N(n,k)`, and the rotated boundaries `αᵢ = [gⁱ ∂Δ]` generate `H̃_{2l}(N(n,k); ℤ)`.

* `NerveArcs.delta`, `NerveArcs.alphaCycle`, `NerveArcs.alphaClass`: `Δ`, the cycle `gⁱ ∂Δ` and
  its class `αᵢ`, for `i : ℤ`, in the reduced homology of set-indexed chains
  (`TopComb.SetChain.RedHom`).
* `NerveArcs.betaCochain`, `NerveArcs.isCocycle_betaCochain`: the paper's cocycle `β̃`, the sum of
  the duals of the simplices `[0, v₀, n-k, v₁, …, (l-1)(n-k), v_{l-1}, l(n-k)]` with
  `vᵢ ∈ (i(n-k), (i+1)(n-k))`.
* `NerveArcs.erase_deltaSet_mem`, `NerveArcs.deltaSet_notMem`: `Δ` is a minimal non-face.
* `NerveArcs.proposition_6_1`: Proposition 6.1, for `k ≤ n - 2`.
* `NerveArcs.remark_6_2`: the first claim of Remark 6.2, every facet of `∂C_{2l+2}(n)` except the
  rotations `gⁱΔ` lies in `N(n, k)`.

The proof is the paper's: `⟨β̃, gⁱ ∂Δ⟩` is `-1` for `i ≡ 0`, `1` for `i ≡ -1` and `0` otherwise
modulo `n - k`; the classes `γᵢ = -∑_{s ≤ i} β̃ g^{-s}` are dual to `α₀, …, α_{n-k-2}`, so these
are linearly independent and, as `H̃_{2l}(N(n,k)) ≅ ℤ^{n-k-1}` (Theorem 3.6 and simplicial
homology as singular homology), a surjective endomorphism argument shows that they span. For
`l = 0` they span by a direct computation in degree `0`.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain TopComb.Nerve TopComb.Nerve.Circular
open Fin.NatCast Fin.CommRing

namespace NerveArcs

variable {n k l : ℕ} [NeZero n]

/-! ### Faces and rotations -/

/-- The faces of `N(n, k)` together with the empty face, the faces of set-indexed chains. -/
abbrev nerveFaces (n k : ℕ) [NeZero n] : Set (Finset (Fin n)) :=
  cxFaces (nerveComplex n k)

theorem nerveFaces_down : ∀ s ∈ nerveFaces n k, ∀ t ⊆ s, t ∈ nerveFaces n k :=
  cxFaces_down _

theorem mem_nerveComplex_iff {s : Finset (Fin n)} :
    s ∈ nerveComplex n k ↔ s.Nonempty ∧ ∃ a, s ⊆ cyclicInterval n a k :=
  mem_nervePre_iff

theorem image_dihedralPerm_mem (g : DihedralGroup n) {s : Finset (Fin n)}
    (hs : s ∈ nerveFaces n k) : s.image (dihedralPerm n g) ∈ nerveFaces n k := by
  rcases hs with rfl | hs
  · exact Or.inl (image_empty _)
  · right
    have := map_dihedralPerm_mem (k := k) g hs
    rwa [Finset.map_eq_image] at this

/-- The rotation `x ↦ x + i` of `ℤ/n`, the element `gⁱ` of the dihedral group. -/
def rot (n : ℕ) [NeZero n] (i : ℤ) : Fin n → Fin n := dihedralPerm n (.r (i : ZMod n))

theorem rot_apply (i : ℤ) (x : Fin n) : rot n i x = x + (i : Fin n) := by
  rw [rot, dihedralPerm_r, map_intCast]

theorem rot_injective (i : ℤ) : Function.Injective (rot n i) := (dihedralPerm n _).injective

theorem image_rot_mem (i : ℤ) {s : Finset (Fin n)} (hs : s ∈ nerveFaces n k) :
    s.image (rot n i) ∈ nerveFaces n k :=
  image_dihedralPerm_mem _ hs

theorem rot_comp (i j : ℤ) : rot n i ∘ rot n j = rot n (i + j) := by
  funext x
  simp only [Function.comp_apply, rot_apply, Int.cast_add]
  ring

theorem rot_zero : rot n 0 = id := by
  funext x
  simp [rot_apply]

/-! ### The simplex `Δ` -/

/-- The vertex pairs `(j(n-k), j(n-k)+1)`, `j = 0, …, l`, of the simplex `Δ`. -/
def deltaPairs (n k l : ℕ) [NeZero n] : List (Fin n × Fin n) :=
  (List.range (l + 1)).map fun j => (((j * (n - k) : ℕ) : Fin n), ((j * (n - k) + 1 : ℕ) : Fin n))

/-- The vertex list `[0, 1, n-k, n-k+1, …, l(n-k), l(n-k)+1]` of `Δ`. -/
def deltaList (n k l : ℕ) [NeZero n] : List (Fin n) :=
  (deltaPairs n k l).flatMap fun p => [p.1, p.2]

/-- The oriented simplex `Δ = [0, 1, n-k, n-k+1, …, l(n-k), l(n-k)+1]` of Section 6. -/
def delta (n k l : ℕ) [NeZero n] : Finset (Fin n) →₀ ℤ := oriented ℤ (deltaList n k l)

/-- The cycle `gⁱ ∂Δ`. -/
def alphaCycle (n k l : ℕ) [NeZero n] (i : ℤ) : Finset (Fin n) →₀ ℤ :=
  chainMap ℤ (rot n i) (bd ℤ (delta n k l))

/-- The regime `k/n = l/(l+1)` with `k ≤ n - 2`, through `q = n - k`. -/
theorem regime_eq (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n) :
    n = (l + 1) * (n - k) ∧ k = l * (n - k) ∧ 2 ≤ n - k := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  have hkq : k = l * q := by nlinarith
  rw [Nat.add_sub_cancel_left]
  refine ⟨?_, hkq, by omega⟩
  rw [hkq]
  ring

/-- `j < j'` gives `j q + q ≤ j' q`. -/
theorem mul_add_le_of_lt {j j' q : ℕ} (h : j < j') : j * q + q ≤ j' * q := by
  have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

theorem mul_le_mul_of_le {j j' q : ℕ} (h : j ≤ j') : j * q ≤ j' * q := Nat.mul_le_mul_right q h

section Regime

variable {q : ℕ} (hn : n = k + q) (hk : k = l * q) (hq : 2 ≤ q)
include hn hk

omit [NeZero n] in
theorem mul_add_lt {j e : ℕ} (hj : j ≤ l) (he : e < q) : j * q + e < n := by
  have := mul_le_mul_of_le (q := q) hj
  omega

theorem val_natCast_mul_add {j e : ℕ} (hj : j ≤ l) (he : e < q) :
    (((j * q + e : ℕ) : Fin n)).val = j * q + e := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (mul_add_lt hn hk hj he)]

theorem val_natCast_mul {j : ℕ} (hj : j ≤ l) (hq0 : 0 < q) :
    (((j * q : ℕ) : Fin n)).val = j * q := by
  simpa using val_natCast_mul_add hn hk hj (e := 0) hq0

omit hk in
theorem deltaPairs_eq : deltaPairs n k l =
    (List.range (l + 1)).map fun j => (((j * q : ℕ) : Fin n), ((j * q + 1 : ℕ) : Fin n)) := by
  rw [deltaPairs, show n - k = q by omega]

include hq

theorem mem_deltaList {x : Fin n} :
    x ∈ deltaList n k l ↔ ∃ j ≤ l, x.val = j * q ∨ x.val = j * q + 1 := by
  rw [deltaList, deltaPairs_eq hn, List.mem_flatMap]
  simp only [List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl | rfl⟩
    · exact ⟨j, by omega, Or.inl (val_natCast_mul hn hk (by omega) (by omega))⟩
    · exact ⟨j, by omega, Or.inr (val_natCast_mul_add hn hk (by omega) (by omega))⟩
  · rintro ⟨j, hj, h | h⟩
    · refine ⟨_, ⟨j, by omega, rfl⟩, Or.inl (Fin.ext ?_)⟩
      rw [h, val_natCast_mul hn hk hj (by omega)]
    · refine ⟨_, ⟨j, by omega, rfl⟩, Or.inr (Fin.ext ?_)⟩
      rw [h, val_natCast_mul_add hn hk hj (by omega)]

theorem deltaList_pairwise : (deltaList n k l).Pairwise (· < ·) := by
  rw [deltaList, deltaPairs_eq hn, List.flatMap_map, List.pairwise_flatMap]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [List.mem_range] at hj
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    rw [Fin.lt_def, val_natCast_mul hn hk (by omega) (by omega),
      val_natCast_mul_add hn hk (by omega) (by omega)]
    omega
  · refine (List.pairwise_lt_range).imp_of_mem fun {j j'} hj hj' hjj' => ?_
    rw [List.mem_range] at hj hj'
    have := mul_add_le_of_lt (q := q) hjj'
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) y (rfl | rfl) <;>
      simp only [Fin.lt_def, val_natCast_mul hn hk (by omega : j ≤ l) (by omega : 0 < q),
        val_natCast_mul hn hk (by omega : j' ≤ l) (by omega : 0 < q),
        val_natCast_mul_add hn hk (by omega : j ≤ l) (by omega : 1 < q),
        val_natCast_mul_add hn hk (by omega : j' ≤ l) (by omega : 1 < q)] <;> omega

theorem deltaList_nodup : (deltaList n k l).Nodup :=
  (deltaList_pairwise hn hk hq).imp ne_of_lt

omit hk hq in
theorem length_deltaList : (deltaList n k l).length = 2 * l + 2 := by
  rw [deltaList, deltaPairs_eq hn, List.flatMap_map, List.length_flatMap]
  simp [List.sum_replicate, List.length_range]
  ring

theorem card_deltaSet : (deltaList n k l).toFinset.card = 2 * l + 2 := by
  rw [List.toFinset_card_of_nodup (deltaList_nodup hn hk hq), length_deltaList hn]

theorem delta_eq_single : delta n k l = single (deltaList n k l).toFinset 1 :=
  oriented_of_pairwise ℤ (deltaList_pairwise hn hk hq)

/-- The facets of `Δ` are faces of `N(n, k)`. -/
theorem erase_deltaSet_mem {v : Fin n} (hv : v ∈ deltaList n k l) :
    (deltaList n k l).toFinset.erase v ∈ nerveComplex n k := by
  have hkn : k < n := by omega
  obtain ⟨j, hj, hvj⟩ := (mem_deltaList hn hk hq).1 hv
  rw [mem_nerveComplex_iff]
  have hcard := card_deltaSet hn hk hq
  refine ⟨?_, ?_⟩
  · rw [← card_pos, card_erase_of_mem (List.mem_toFinset.2 hv)]
    omega
  -- the arc starts right after `v` if `v = j q`, at `(j + 1) q` if `v = j q + 1`
  have hjq := mul_le_mul_of_le (q := q) hj
  have hlq : l * q + q = n := by omega
  rcases hvj with hvj | hvj
  · refine ⟨((j * q + 1 : ℕ) : Fin n), fun y hy => ?_⟩
    obtain ⟨hyv, hy⟩ := mem_erase.1 hy
    obtain ⟨j', hj', hyj'⟩ := (mem_deltaList hn hk hq).1 (List.mem_toFinset.1 hy)
    rw [mem_cyclicInterval_iff hkn, val_natCast_mul_add hn hk hj (by omega)]
    have hj'q := mul_le_mul_of_le (q := q) hj'
    rcases lt_trichotomy j j' with h | rfl | h
    · have := mul_add_le_of_lt (q := q) h
      omega
    · have : y.val ≠ v.val := fun h => hyv (Fin.ext h)
      omega
    · have := mul_add_le_of_lt (q := q) h
      omega
  · rcases Nat.lt_or_ge j l with hjl | hjl
    · refine ⟨((j * q + q : ℕ) : Fin n), fun y hy => ?_⟩
      obtain ⟨hyv, hy⟩ := mem_erase.1 hy
      obtain ⟨j', hj', hyj'⟩ := (mem_deltaList hn hk hq).1 (List.mem_toFinset.1 hy)
      have hjl' := mul_add_le_of_lt (q := q) hjl
      rw [mem_cyclicInterval_iff hkn, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hj'q := mul_le_mul_of_le (q := q) hj'
      rcases lt_trichotomy j j' with h | rfl | h
      · have := mul_add_le_of_lt (q := q) h
        omega
      · have : y.val ≠ v.val := fun h => hyv (Fin.ext h)
        omega
      · have := mul_add_le_of_lt (q := q) h
        omega
    · refine ⟨0, fun y hy => ?_⟩
      obtain ⟨hyv, hy⟩ := mem_erase.1 hy
      obtain ⟨j', hj', hyj'⟩ := (mem_deltaList hn hk hq).1 (List.mem_toFinset.1 hy)
      rw [mem_cyclicInterval_iff hkn, Fin.val_zero]
      have hj'q := mul_le_mul_of_le (q := q) hj'
      have hjl' : j = l := by omega
      subst hjl'
      rcases Nat.lt_or_ge j' j with h | h
      · have := mul_add_le_of_lt (q := q) h
        omega
      · have : j' = j := by omega
        subst this
        have : y.val ≠ v.val := fun h => hyv (Fin.ext h)
        omega

/-- The rotated boundaries `gⁱ ∂Δ` are cycles of `N(n, k)` in degree `2l`. -/
theorem alphaCycle_mem (i : ℤ) : alphaCycle n k l i ∈ cycles ℤ (nerveFaces n k) (2 * l) := by
  refine chainMap_mem_cycles (rot_injective i) (fun s hs => image_rot_mem i hs) ⟨?_, bd_bd ℤ _⟩
  rw [delta_eq_single hn hk hq, bd_single_one, bdFace]
  refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (single_mem_supported ℤ _ ?_)
  refine ⟨Or.inr (erase_deltaSet_mem hn hk hq (List.mem_toFinset.1 hv)), ?_⟩
  rw [card_erase_of_mem hv, card_deltaSet hn hk hq]
  omega

end Regime

/-! ### The cocycle `β̃` -/

/-- The faces `B = [0, v₀, n-k, v₁, …, (l-1)(n-k), v_{l-1}, l(n-k)]` with `vᵢ` in the open block
`(i(n-k), (i+1)(n-k))`: the faces with `2l+1` vertices in `[0, k]` containing every multiple
`j(n-k)`, `j ≤ l`, with exactly one vertex in each block `j < l`. -/
def IsBetaFace (n k l : ℕ) [NeZero n] (t : Finset (Fin n)) : Prop :=
  t.card = 2 * l + 1 ∧ (∀ x ∈ t, x.val ≤ k) ∧ (∀ j ≤ l, ((j * (n - k) : ℕ) : Fin n) ∈ t) ∧
    (∀ j < l, ∃ x ∈ t, x.val / (n - k) = j ∧ x.val % (n - k) ≠ 0) ∧
    ∀ x ∈ t, ∀ y ∈ t, x.val % (n - k) ≠ 0 → y.val % (n - k) ≠ 0 →
      x.val / (n - k) = y.val / (n - k) → x = y

open Classical in
/-- The cochain `β̃ = ∑_{B ∈ 𝔅} B^∨` of Section 6 (each `B` is listed in increasing order). -/
def betaCochain (n k l : ℕ) [NeZero n] (t : Finset (Fin n)) : ℤ :=
  if IsBetaFace n k l t then 1 else 0

section Regime

variable {q : ℕ} (hn : n = k + q) (hk : k = l * q) (hq : 2 ≤ q)
include hn hk hq

omit [NeZero n] in
theorem block_le (x : Fin n) : x.val / q ≤ l := by
  have hx := x.isLt
  have : x.val < (l + 1) * q := by rw [Nat.succ_mul]; omega
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 this)

omit [NeZero n] hn hk in
theorem val_eq_block (x : Fin n) : x.val = x.val / q * q + x.val % q ∧ x.val % q < q :=
  ⟨(Nat.div_add_mod' x.val q).symm, Nat.mod_lt _ (by omega)⟩

theorem eq_natCast_of_mod_eq_zero {x : Fin n} (hx : x.val % q = 0) :
    x = (((x.val / q) * q : ℕ) : Fin n) := by
  refine Fin.ext ?_
  rw [val_natCast_mul hn hk (block_le hn hk hq x) (by omega)]
  have := (val_eq_block hq x).1
  omega

/-- If a face of `N(n, k)` contains every multiple of `q = n - k`, it misses one of the open
blocks between consecutive multiples. -/
theorem exists_block_missed {σ : Finset (Fin n)} (hσ : σ ∈ nerveComplex n k)
    (hmult : ∀ j ≤ l, ((j * q : ℕ) : Fin n) ∈ σ) :
    ∃ j₀ ≤ l, ∀ x ∈ σ, x.val % q ≠ 0 → x.val / q ≠ j₀ := by
  have hkn : k < n := by omega
  obtain ⟨-, a, ha⟩ := mem_nerveComplex_iff.1 hσ
  obtain ⟨hab, he⟩ := val_eq_block hq a
  have hb := block_le hn hk hq a
  have hbq := mul_le_mul_of_le (q := q) hb
  -- the arc starts at a multiple of `q`
  have he0 : a.val % q = 0 := by
    by_contra hne
    have := (mem_cyclicInterval_iff hkn).1 (ha (hmult _ hb))
    rw [val_natCast_mul hn hk hb (by omega)] at this
    omega
  refine ⟨if a.val / q = 0 then l else a.val / q - 1, ?_, fun x hx hxq hxb => ?_⟩
  · split_ifs
    · exact le_rfl
    · exact le_trans (Nat.sub_le _ _) hb
  obtain ⟨hxv, hxe⟩ := val_eq_block hq x
  have hxin := (mem_cyclicInterval_iff hkn).1 (ha hx)
  split_ifs at hxb with h0
  · rw [hxb] at hxv
    rw [h0, zero_mul] at hab
    omega
  · have : x.val / q * q + q = a.val / q * q := by
      rw [hxb, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    omega

/-- **`β̃` is a cocycle** (Section 6): in the boundary of a face `σ` with `2l+2` vertices, at
most two faces lie in the support of `β̃`, and they are `σ ∖ {u}`, `σ ∖ {v}` for two consecutive
vertices `u, v` of `σ`, with opposite signs. -/
theorem isCocycle_betaCochain : IsCocycle (nerveFaces n k) (betaCochain n k l) (2 * l) := by
  classical
  have hnk : n - k = q := by omega
  refine isCocycle_of_forall _ _ fun σ ⟨hσS, hσc⟩ => ?_
  have hσ : σ ∈ nerveComplex n k := by
    rcases hσS with rfl | h
    · simp at hσc
    · exact h
  rw [pair_bdFace]
  by_contra hne
  obtain ⟨x₀, hx₀σ, hx₀⟩ : ∃ x₀ ∈ σ, IsBetaFace n k l (σ.erase x₀) := by
    by_contra h
    push Not at h
    exact hne (sum_eq_zero fun x hx => by simp [betaCochain, h x hx])
  simp only [IsBetaFace, hnk] at hx₀
  obtain ⟨-, hTk, hTmult, hTblk, hTuniq⟩ := hx₀
  have hmult : ∀ j ≤ l, ((j * q : ℕ) : Fin n) ∈ σ := fun j hj => mem_of_mem_erase (hTmult j hj)
  have hmod : ∀ j ≤ l, (((j * q : ℕ) : Fin n)).val % q = 0 := fun j hj => by
    rw [val_natCast_mul hn hk hj (by omega), Nat.mul_mod_left]
  -- `x₀` is not a multiple of `q`
  have hx₀q : x₀.val % q ≠ 0 := by
    intro h
    have := hTmult _ (block_le hn hk hq x₀)
    rw [← eq_natCast_of_mod_eq_zero hn hk hq h] at this
    exact (mem_erase.1 this).1 rfl
  -- `x₀` lies in a block `j₁ < l`, which contains one more vertex `y₀` of `σ`
  obtain ⟨j₀, hj₀, hmiss⟩ := exists_block_missed hn hk hq hσ hmult
  have hj₀l : j₀ = l := by
    by_contra h
    obtain ⟨z, hz, hzb, hzq⟩ := hTblk j₀ (by omega)
    exact hmiss z (mem_of_mem_erase hz) hzq hzb
  have hx₀b : x₀.val / q < l := lt_of_le_of_ne (block_le hn hk hq x₀) (hj₀l ▸ hmiss x₀ hx₀σ hx₀q)
  obtain ⟨y₀, hy₀T, hy₀b, hy₀q⟩ := hTblk _ hx₀b
  obtain ⟨hy₀x₀, hy₀σ⟩ := mem_erase.1 hy₀T
  -- the vertices of `σ` whose deletion lies in the support of `β̃` are `x₀` and `y₀`
  have hsupp : ∀ x ∈ σ, IsBetaFace n k l (σ.erase x) ↔ x = x₀ ∨ x = y₀ := by
    intro x hx
    simp only [IsBetaFace, hnk]
    constructor
    · rintro ⟨-, -, -, -, huniq⟩
      by_contra h
      push Not at h
      exact hy₀x₀ (huniq _ (mem_erase.2 ⟨h.2.symm, hy₀σ⟩) _ (mem_erase.2 ⟨h.1.symm, hx₀σ⟩)
        hy₀q hx₀q hy₀b)
    · rintro (rfl | rfl)
      · refine ⟨?_, hTk, hTmult, hTblk, hTuniq⟩
        rw [card_erase_of_mem hx, hσc]
        rfl
      · have hx₀k : x₀.val ≤ k := by
          obtain ⟨hv, he⟩ := val_eq_block hq x₀
          have := mul_add_le_of_lt (q := q) hx₀b
          omega
        refine ⟨by rw [card_erase_of_mem hx, hσc]; rfl, fun z hz => ?_, fun j hj => ?_,
          fun j hj => ?_, fun z hz w hw hzq hwq hzw => ?_⟩
        · by_cases hzx : z = x₀
          · rw [hzx]; exact hx₀k
          · exact hTk z (mem_erase.2 ⟨hzx, mem_of_mem_erase hz⟩)
        · refine mem_erase.2 ⟨fun h => hy₀q ?_, hmult j hj⟩
          rw [← h]
          exact hmod j hj
        · obtain ⟨z, hz, hzb, hzq⟩ := hTblk j hj
          by_cases hzy : z = x
          · refine ⟨x₀, mem_erase.2 ⟨hy₀x₀.symm, hx₀σ⟩, ?_, hx₀q⟩
            rw [hzy] at hzb
            rw [← hy₀b]
            exact hzb
          · exact ⟨z, mem_erase.2 ⟨hzy, mem_of_mem_erase hz⟩, hzb, hzq⟩
        · obtain ⟨hzy, hzσ⟩ := mem_erase.1 hz
          obtain ⟨hwy, hwσ⟩ := mem_erase.1 hw
          by_cases hzx : z = x₀
          · by_cases hwx : w = x₀
            · rw [hzx, hwx]
            · exact absurd (hTuniq w (mem_erase.2 ⟨hwx, hwσ⟩) x (mem_erase.2 ⟨hy₀x₀, hy₀σ⟩) hwq
                hy₀q (by rw [← hzw, hzx, hy₀b])) hwy
          · by_cases hwx : w = x₀
            · exact absurd (hTuniq z (mem_erase.2 ⟨hzx, hzσ⟩) x (mem_erase.2 ⟨hy₀x₀, hy₀σ⟩) hzq
                hy₀q (by rw [hzw, hwx, hy₀b])) hzy
            · exact hTuniq z (mem_erase.2 ⟨hzx, hzσ⟩) w (mem_erase.2 ⟨hwx, hwσ⟩) hzq hwq hzw
  have hsum : ∑ x ∈ σ, sgn ℤ σ x * betaCochain n k l (σ.erase x) =
      sgn ℤ σ x₀ + sgn ℤ σ y₀ := by
    rw [← sum_filter_add_sum_filter_not σ (fun x => x = x₀ ∨ x = y₀)]
    rw [sum_eq_zero (s := σ.filter fun x => ¬(x = x₀ ∨ x = y₀)) fun x hx => by
      rw [mem_filter] at hx
      simp [betaCochain, (hsupp x hx.1).not.2 hx.2]]
    have : σ.filter (fun x => x = x₀ ∨ x = y₀) = {x₀, y₀} := by
      ext x
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨hx₀σ, Or.inl rfl⟩
        · exact ⟨hy₀σ, Or.inr rfl⟩
    rw [this, sum_pair (Ne.symm hy₀x₀), add_zero]
    simp [betaCochain, (hsupp x₀ hx₀σ).2 (Or.inl rfl), (hsupp y₀ hy₀σ).2 (Or.inr rfl)]
  -- `x₀` and `y₀` are consecutive vertices of `σ`
  have hadj : ∀ u ∈ σ, ∀ v ∈ σ, (u = x₀ ∧ v = y₀ ∨ u = y₀ ∧ v = x₀) → u < v →
      pos σ v = pos σ u + 1 := by
    intro u hu v hv huv hlt
    have hb : u.val / q = v.val / q := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hy₀b.symm
      · exact hy₀b
    have huq : u.val % q ≠ 0 := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hbetween : ∀ z ∈ σ, u < z → z < v → False := by
      intro z hz huz hzv
      rw [Fin.lt_def] at huz hzv
      obtain ⟨hu, -⟩ := val_eq_block hq u
      obtain ⟨hv', hve⟩ := val_eq_block hq v
      obtain ⟨hz', hze⟩ := val_eq_block hq z
      have hzb : z.val / q = u.val / q := by
        refine le_antisymm ?_ (Nat.div_le_div_right huz.le)
        rw [hb]
        exact Nat.div_le_div_right hzv.le
      have hzq : z.val % q ≠ 0 := by
        rw [hzb] at hz'
        omega
      have hzx : z ≠ x₀ := by
        rintro rfl
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have := hTuniq z (mem_erase.2 ⟨hzx, hz⟩) y₀ hy₀T hzq hy₀q (by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      subst this
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    unfold pos
    rw [show σ.filter (· < v) = insert u (σ.filter (· < u)) by
      ext z
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hz, hzv⟩
        rcases lt_trichotomy z u with h | rfl | h
        · exact Or.inr ⟨hz, h⟩
        · exact Or.inl rfl
        · exact (hbetween z hz h hzv).elim
      · rintro (rfl | ⟨hz, hzu⟩)
        · exact ⟨hu, hlt⟩
        · exact ⟨hz, hzu.trans hlt⟩]
    rw [card_insert_of_notMem (by simp)]
  apply hne
  rw [hsum]
  rcases lt_or_gt_of_ne hy₀x₀ with h | h
  · rw [sgn, sgn, hadj y₀ hy₀σ x₀ hx₀σ (Or.inr ⟨rfl, rfl⟩) h, pow_succ]
    ring
  · rw [sgn, sgn, hadj x₀ hx₀σ y₀ hy₀σ (Or.inl ⟨rfl, rfl⟩) h, pow_succ]
    ring

/-- A criterion for the support of `β̃`: the multiples `j q`, `j ≤ l`, and the vertices
`j q + e`, `j < l`, for a fixed offset `0 < e < q`. -/
theorem isBetaFace_of {e : ℕ} (he : 0 < e) (heq : e < q) {t : Finset (Fin n)}
    (hcard : t.card = 2 * l + 1)
    (ht : ∀ x : Fin n, x ∈ t ↔ ∃ j ≤ l, x.val = j * q ∨ (j < l ∧ x.val = j * q + e)) :
    IsBetaFace n k l t := by
  have hnk : n - k = q := by omega
  have hdiv : ∀ j r, r < q → (j * q + r) / q = j ∧ (j * q + r) % q = r := fun j r hr => by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  simp only [IsBetaFace, hnk]
  refine ⟨hcard, fun x hx => ?_, fun j hj => ?_, fun j hj => ?_, fun x hx y hy hxq hyq hxy => ?_⟩
  · obtain ⟨j, hj, h | ⟨hjl, h⟩⟩ := (ht x).1 hx
    · have := mul_le_mul_of_le (q := q) hj
      omega
    · have := mul_add_le_of_lt (q := q) hjl
      omega
  · refine (ht _).2 ⟨j, hj, Or.inl (val_natCast_mul hn hk hj (by omega))⟩
  · refine ⟨((j * q + e : ℕ) : Fin n), (ht _).2 ⟨j, hj.le, Or.inr ⟨hj,
      val_natCast_mul_add hn hk hj.le heq⟩⟩, ?_⟩
    rw [val_natCast_mul_add hn hk hj.le heq]
    exact ⟨(hdiv j e heq).1, by rw [(hdiv j e heq).2]; omega⟩
  · obtain ⟨j, -, hx' | ⟨-, hx'⟩⟩ := (ht x).1 hx
    · exact absurd (by rw [hx', Nat.mul_mod_left]) hxq
    obtain ⟨j', -, hy' | ⟨-, hy'⟩⟩ := (ht y).1 hy
    · exact absurd (by rw [hy', Nat.mul_mod_left]) hyq
    rw [hx', hy', (hdiv j e heq).1, (hdiv j' e heq).1] at hxy
    exact Fin.ext (by rw [hx', hy', hxy])

omit hn hq in
/-- If the largest vertex `m` of a face `σ` lies outside `[0, k]`, the evaluation of `β̃` on
`∂σ` is the term of `σ ∖ {m}`. -/
theorem pair_beta_bdFace_of_max {σ : Finset (Fin n)} {m : Fin n} (hm : m ∈ σ) (hmk : k < m.val)
    (hmax : ∀ x ∈ σ, x ≤ m) :
    pair ℤ (betaCochain n k l) (bdFace ℤ σ) =
      (-1) ^ (σ.card - 1) * betaCochain n k l (σ.erase m) := by
  classical
  rw [pair_bdFace, Finset.sum_eq_single m]
  · congr 1
    rw [sgn, pos]
    congr 1
    rw [show σ.filter (· < m) = σ.erase m by
      ext x
      simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨ne_of_lt h.2, h.1⟩, fun h => ⟨h.2, lt_of_le_of_ne (hmax x h.2) h.1⟩⟩,
      card_erase_of_mem hm]
  · intro v _ hvm
    have : ¬ IsBetaFace n k l (σ.erase v) := fun h =>
      absurd (h.2.1 m (mem_erase.2 ⟨Ne.symm hvm, hm⟩)) (by omega)
    simp [betaCochain, this]
  · intro h
    exact absurd hm h

end Regime

/-! ### The pairings `⟨β̃, gⁱ ∂Δ⟩` -/

/-- The pairing `⟨β̃, gⁱ ∂Δ⟩`. -/
def betaPair (n k l : ℕ) [NeZero n] (i : ℤ) : ℤ := pair ℤ (betaCochain n k l) (alphaCycle n k l i)

theorem alphaCycle_eq (i : ℤ) :
    alphaCycle n k l i = bd ℤ (oriented ℤ ((deltaList n k l).map (rot n i))) := by
  rw [alphaCycle, ← bd_chainMap ℤ (rot_injective i), delta, chainMap_oriented]

section Regime

variable {q : ℕ} (hn : n = k + q) (hk : k = l * q) (hq : 2 ≤ q)
include hn hk hq

omit hq in
/-- `Δ` is invariant under `g^{n-k}`, as an oriented simplex. -/
theorem chainMap_rot_delta : chainMap ℤ (rot n q) (delta n k l) = delta n k l := by
  set f : ℕ → Fin n × Fin n := fun j => (((j * q : ℕ) : Fin n), ((j * q + 1 : ℕ) : Fin n))
  set g : Fin n × Fin n → List (Fin n) := fun p => [p.1, p.2]
  have hf : ∀ j, Prod.map (rot n q) (rot n q) (f j) = f (j + 1) := fun j => by
    simp only [f, Prod.map, rot_apply, Int.cast_natCast]
    refine Prod.ext ?_ ?_ <;> push_cast <;> ring
  have hl : f (l + 1) = f 0 := by
    simp only [f, show (l + 1) * q = n by rw [hn, hk]; ring]
    simp
  have hmap : ((deltaList n k l).map (rot n q)) =
      (((List.range (l + 1)).map f).map (Prod.map (rot n q) (rot n q))).flatMap g := by
    rw [deltaList, deltaPairs_eq hn]
    simp [f, g, List.map_flatMap, List.flatMap_map, Function.comp_def]
  rw [delta, chainMap_oriented, hmap, deltaList, deltaPairs_eq hn]
  apply oriented_flatten_perm
  change List.Perm _ ((List.range (l + 1)).map f)
  rw [List.map_map]
  have e1 : (List.range (l + 1)).map (Prod.map (rot n q) (rot n q) ∘ f) =
      (List.range l).map (fun j => f (j + 1)) ++ [f 0] := by
    rw [List.range_succ, List.map_append]
    simp [hf, hl, Function.comp_def]
  have e2 : (List.range (l + 1)).map f = f 0 :: (List.range l).map (fun j => f (j + 1)) := by
    rw [List.range_succ_eq_map]
    simp [Function.comp_def]
  rw [e1, e2]
  exact List.perm_append_singleton _ _

omit hq in
/-- `gⁱ ∂Δ` depends only on `i` modulo `n - k`. -/
theorem alphaCycle_add (i : ℤ) : alphaCycle n k l (i + q) = alphaCycle n k l i := by
  rw [alphaCycle, alphaCycle, ← rot_comp, ← chainMap_comp, ← bd_chainMap ℤ (rot_injective _),
    chainMap_rot_delta hn hk]

omit hq in
theorem betaPair_add (i : ℤ) : betaPair n k l (i + q) = betaPair n k l i := by
  rw [betaPair, betaPair, alphaCycle_add hn hk]

/-- `⟨β̃, gⁱ ∂Δ⟩ = 0` for `0 < i < n - k - 1`: the simplex `gⁱ Δ` avoids the vertex `0`. -/
theorem betaPair_of_pos {i : ℕ} (hi : 1 ≤ i) (hiq : i + 2 ≤ q) : betaPair n k l i = 0 := by
  classical
  rw [betaPair, alphaCycle_eq, oriented_eq_smul, map_smul, bd_single_one, map_smul, pair_bdFace,
    smul_eq_mul]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun v _ => ?_)
  have h0 : ((0 * (n - k) : ℕ) : Fin n) ∉
      (((deltaList n k l).map (rot n i)).toFinset.erase v) := by
    rw [zero_mul, Nat.cast_zero]
    intro h
    obtain ⟨y, hy, hy0⟩ := List.mem_map.1 (List.mem_toFinset.1 (mem_of_mem_erase h))
    obtain ⟨j, hj, hyj⟩ := (mem_deltaList hn hk hq).1 hy
    have hjq := mul_le_mul_of_le (q := q) hj
    have := congrArg Fin.val hy0
    rw [rot_apply, Int.cast_natCast, Fin.val_add, Fin.val_natCast,
      Nat.mod_eq_of_lt (show i < n by omega), Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have : ¬ IsBetaFace n k l (((deltaList n k l).map (rot n i)).toFinset.erase v) :=
    fun h => h0 (h.2.2.1 0 (Nat.zero_le _))
  simp [betaCochain, this]

/-- `⟨β̃, ∂Δ⟩ = -1`: only the facet `Δ ∖ {l(n-k)+1}` lies in the support of `β̃`. -/
theorem betaPair_zero : betaPair n k l 0 = -1 := by
  classical
  have hdl : ∀ x, x ∈ deltaList n k l ↔ _ := fun x => mem_deltaList hn hk hq (x := x)
  set top : Fin n := ((l * q + 1 : ℕ) : Fin n)
  have htop : top.val = l * q + 1 := val_natCast_mul_add hn hk le_rfl (by omega)
  have htopΔ : top ∈ (deltaList n k l).toFinset :=
    List.mem_toFinset.2 ((hdl _).2 ⟨l, le_rfl, Or.inr htop⟩)
  have hmax : ∀ x ∈ (deltaList n k l).toFinset, x ≤ top := fun x hx => by
    obtain ⟨j, hj, h⟩ := (hdl x).1 (List.mem_toFinset.1 hx)
    have := mul_le_mul_of_le (q := q) hj
    rw [Fin.le_def, htop]
    omega
  have hβ : IsBetaFace n k l ((deltaList n k l).toFinset.erase top) := by
    refine isBetaFace_of hn hk hq (e := 1) (by omega) (by omega)
      (by rw [card_erase_of_mem htopΔ, card_deltaSet hn hk hq]; rfl) fun x => ?_
    rw [mem_erase, List.mem_toFinset, hdl]
    constructor
    · rintro ⟨hxt, j, hj, h | h⟩
      · exact ⟨j, hj, Or.inl h⟩
      · refine ⟨j, hj, Or.inr ⟨lt_of_le_of_ne hj fun hjl => hxt (Fin.ext ?_), h⟩⟩
        rw [h, htop, hjl]
    · rintro ⟨j, hj, h | ⟨hjl, h⟩⟩
      · refine ⟨fun hxt => ?_, j, hj, Or.inl h⟩
        have := congrArg Fin.val hxt
        have := mul_le_mul_of_le (q := q) hj
        omega
      · refine ⟨fun hxt => ?_, j, hj, Or.inr h⟩
        have := congrArg Fin.val hxt
        have := mul_add_le_of_lt (q := q) hjl
        omega
  rw [betaPair, alphaCycle_eq, rot_zero, List.map_id, ← delta, delta_eq_single hn hk hq,
    bd_single_one, pair_beta_bdFace_of_max hk htopΔ (by omega) hmax, card_deltaSet hn hk hq]
  simp only [betaCochain, hβ, ite_true, mul_one, show 2 * l + 2 - 1 = 2 * l + 1 by omega,
    pow_succ, pow_mul]
  norm_num

/-- `⟨β̃, g⁻¹ ∂Δ⟩ = 1`: here `g⁻¹ Δ = -[0, n-k-1, n-k, …, l(n-k)-1, l(n-k), n-1]`, and only the
facet without `n - 1` lies in the support of `β̃`. -/
theorem betaPair_neg_one : betaPair n k l (-1) = 1 := by
  classical
  have hdl : ∀ x, x ∈ deltaList n k l ↔ _ := fun x => mem_deltaList hn hk hq (x := x)
  obtain ⟨tl, htl⟩ : ∃ tl, deltaList n k l = 0 :: tl := by
    refine ⟨(deltaList n k l).tail, ?_⟩
    rw [deltaList, deltaPairs_eq hn, List.range_succ_eq_map]
    simp
  have hnd := deltaList_nodup hn hk hq (l := l)
  have hpw := deltaList_pairwise hn hk hq (l := l)
  have hlen := length_deltaList hn (k := k) (l := l)
  rw [htl, List.nodup_cons] at hnd
  rw [htl, List.pairwise_cons] at hpw
  rw [htl, List.length_cons] at hlen
  have hmemtl : ∀ y, y ∈ tl ↔ y ∈ deltaList n k l ∧ y ≠ 0 := fun y => by
    rw [htl, List.mem_cons]
    exact ⟨fun h => ⟨Or.inr h, fun h0 => hnd.1 (h0 ▸ h)⟩, fun h => h.1.resolve_left h.2⟩
  have hn2 : 2 ≤ n := by have := mul_le_mul_of_le (q := q) (Nat.zero_le l); omega
  have hval1 : ∀ x : Fin n, x.val + 1 < n → (x + 1).val = x.val + 1 := fun x hx => by
    rw [Fin.val_add, Fin.val_one', Nat.one_mod_eq_one.2 (by omega), Nat.mod_eq_of_lt hx]
  set top : Fin n := ((n - 1 : ℕ) : Fin n)
  have htopv : top.val = n - 1 := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hrot : ∀ x : Fin n, rot n (-1) x = x - 1 := fun x => by
    rw [rot_apply]
    push_cast
    ring
  set rest := tl.map (rot n (-1))
  have hmemrest : ∀ x, x ∈ rest ↔ x + 1 ∈ tl := fun x => by
    simp only [rest, List.mem_map, hrot]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [sub_add_cancel]
    · exact fun h => ⟨x + 1, h, add_sub_cancel_right x 1⟩
  have hval_rest : ∀ x ∈ rest, x.val + 1 < n := fun x hx => by
    by_contra h
    have hx1 : x + 1 = 0 := by
      have : x.val = n - 1 := by have := x.isLt; omega
      rw [Fin.ext_iff, Fin.val_add, this, Fin.val_one', Nat.one_mod_eq_one.2 (by omega),
        Nat.sub_add_cancel (by omega), Nat.mod_self, Fin.val_zero]
    exact ((hmemtl _).1 ((hmemrest x).1 hx)).2 hx1
  have hrest_lt : ∀ x ∈ rest, x < top := fun x hx => by
    rw [Fin.lt_def, htopv]
    have := hval_rest x hx
    omega
  have hrestpw : rest.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine hpw.2.imp_of_mem fun {a b} ha hb hab => ?_
    have ha0 := hpw.1 a ha
    have hb0 := hpw.1 b hb
    rw [Fin.lt_def, Fin.val_zero] at ha0 hb0
    rw [Fin.lt_def] at hab
    have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.one_mod_eq_one.2 (by omega)]
    rw [hrot, hrot, Fin.lt_def, Fin.coe_sub_iff_le.2 (by rw [Fin.le_def, h1]; omega),
      Fin.coe_sub_iff_le.2 (by rw [Fin.le_def, h1]; omega), h1]
    omega
  have hsorted : (rest ++ [top]).Pairwise (· < ·) :=
    List.pairwise_append.2 ⟨hrestpw, List.pairwise_singleton _ _,
      fun x hx y hy => (List.mem_singleton.1 hy) ▸ hrest_lt x hx⟩
  have hrestlen : rest.length = 2 * l + 1 := by
    simp only [rest, List.length_map]
    omega
  have horient : oriented ℤ (top :: rest) =
      (-1) ^ rest.length • single (rest ++ [top]).toFinset 1 := by
    have := oriented_append_cons ℤ rest top []
    rw [List.append_nil, oriented_of_pairwise ℤ hsorted] at this
    rw [this, smul_smul, ← pow_add, ← two_mul, pow_mul]
    simp
  have hL : (deltaList n k l).map (rot n (-1)) = top :: rest := by
    rw [htl, List.map_cons, hrot, zero_sub, ← natCast_pred_eq_neg_one]
  set σ := (rest ++ [top]).toFinset
  have htopσ : top ∈ σ := List.mem_toFinset.2 (List.mem_append_right _ (List.mem_singleton_self _))
  have hσcard : σ.card = 2 * l + 2 := by
    rw [List.toFinset_card_of_nodup (hsorted.imp ne_of_lt), List.length_append, hrestlen]
    rfl
  have hmax : ∀ x ∈ σ, x ≤ top := fun x hx => by
    rcases List.mem_append.1 (List.mem_toFinset.1 hx) with h | h
    · exact (hrest_lt x h).le
    · rw [List.mem_singleton.1 h]
  have hβ : IsBetaFace n k l (σ.erase top) := by
    refine isBetaFace_of hn hk hq (e := q - 1) (by omega) (by omega)
      (by rw [card_erase_of_mem htopσ, hσcard]; rfl) fun x => ?_
    have hxσ : x ∈ σ.erase top ↔ x ∈ rest := by
      rw [mem_erase, List.mem_toFinset, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨hxt, h | h⟩
        · exact h
        · exact absurd h hxt
      · exact fun h => ⟨(hrest_lt x h).ne, Or.inl h⟩
    rw [hxσ]
    constructor
    · intro hx
      have hx1 := hval1 x (hval_rest x hx)
      obtain ⟨j, hj, h⟩ := (hdl _).1 ((hmemtl _).1 ((hmemrest x).1 hx)).1
      rw [hx1] at h
      rcases h with h | h
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · simp at h
          · omega⟩
        refine ⟨j', by omega, Or.inr ⟨by omega, ?_⟩⟩
        rw [Nat.succ_mul] at h
        omega
      · exact ⟨j, hj, Or.inl (by omega)⟩
    · rintro ⟨j, hj, h | ⟨hjl, h⟩⟩
      · have hlt : x.val + 1 < n := by
          have := mul_le_mul_of_le (q := q) hj
          omega
        refine (hmemrest x).2 ((hmemtl _).2 ⟨(hdl _).2 ⟨j, hj, Or.inr ?_⟩, fun h0 => ?_⟩)
        · rw [hval1 x hlt, h]
        · have := congrArg Fin.val h0
          rw [hval1 x hlt, Fin.val_zero] at this
          omega
      · have hj1 := mul_add_le_of_lt (q := q) hjl
        have hlt : x.val + 1 < n := by omega
        refine (hmemrest x).2 ((hmemtl _).2 ⟨(hdl _).2 ⟨j + 1, by omega, Or.inl ?_⟩, fun h0 => ?_⟩)
        · rw [hval1 x hlt, h, Nat.succ_mul]
          omega
        · have := congrArg Fin.val h0
          rw [hval1 x hlt, Fin.val_zero] at this
          omega
  rw [betaPair, alphaCycle_eq, hL, horient, map_smul, bd_single_one, map_smul,
    pair_beta_bdFace_of_max hk htopσ (by omega) hmax, hσcard, hrestlen]
  simp only [betaCochain, hβ, ite_true, mul_one, show 2 * l + 2 - 1 = 2 * l + 1 by omega,
    smul_eq_mul]
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- `⟨β̃, gᵗ ∂Δ⟩` for `|t| < n - k`: `-1` for `t = 0`, `1` for `t ≡ -1` and `0` otherwise. -/
theorem betaPair_eq {t : ℤ} (ht : -(q : ℤ) < t) (ht' : t < q) :
    betaPair n k l t = if t = 0 then -1 else if t = -1 ∨ t = q - 1 then 1 else 0 := by
  by_cases h0 : t = 0
  · subst h0
    rw [betaPair_zero hn hk hq]
    simp
  by_cases h1 : t = -1
  · subst h1
    rw [betaPair_neg_one hn hk hq]
    simp
  by_cases h2 : t = q - 1
  · rw [h2, show (q : ℤ) - 1 = -1 + q by ring, betaPair_add hn hk, betaPair_neg_one hn hk hq]
    simp
    omega
  simp only [h0, h1, h2, or_self, ite_false]
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [← betaPair_add hn hk t, show t + q = ((t + q).toNat : ℕ) by omega,
      betaPair_of_pos hn hk hq (by omega) (by omega)]
  · rw [show t = (t.toNat : ℕ) by omega, betaPair_of_pos hn hk hq (by omega) (by omega)]

/-- `Δ` is not a face of `N(n, k)`: otherwise `∂Δ` would be a boundary, against
`⟨β̃, ∂Δ⟩ = -1`. With `erase_deltaSet_mem`, `Δ` is a minimal non-face. -/
theorem deltaSet_notMem : (deltaList n k l).toFinset ∉ nerveComplex n k := by
  intro hΔ
  have h0 := betaPair_zero hn hk hq (n := n) (l := l)
  rw [betaPair, alphaCycle_eq, rot_zero, List.map_id, ← delta, delta_eq_single hn hk hq] at h0
  have := isCocycle_betaCochain hn hk hq (single (deltaList n k l).toFinset 1)
    (single_mem_supported ℤ _ ⟨Or.inr hΔ, by rw [card_deltaSet hn hk hq]⟩)
  rw [this] at h0
  exact absurd h0 (by norm_num)

end Regime

/-! ### Proposition 6.1 -/

/-- The regime `k/n = l/(l+1)`: `k < n`, `n = k + (n - k)` and `k = l (n - k)`. -/
theorem regime_eq' (h : k * (l + 1) = l * n) :
    k < n ∧ n = k + (n - k) ∧ k = l * (n - k) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hkn : k < n := by
    by_contra hkn
    push Not at hkn
    nlinarith
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hkn.le
  rw [Nat.add_sub_cancel_left]
  exact ⟨hkn, rfl, by nlinarith⟩

/-- The cycles `gⁱ ∂Δ` lie in `N(n, k)` in the whole regime `k/n = l/(l+1)`; for `k = n - 1` the
list of `Δ` repeats a vertex and the cycle is `0`. -/
theorem alphaCycle_mem_of_regime (h : k * (l + 1) = l * n) (i : ℤ) :
    alphaCycle n k l i ∈ cycles ℤ (nerveFaces n k) (2 * l) := by
  obtain ⟨hkn, hn, hk⟩ := regime_eq' h
  rcases Nat.lt_or_ge (n - k) 2 with hq | hq
  · have hq1 : n - k = 1 := by omega
    have : delta n k l = 0 := by
      refine oriented_of_not_nodup ℤ fun hnd => ?_
      have := hnd.length_le_card
      rw [length_deltaList hn, Fintype.card_fin] at this
      rw [hq1, mul_one] at hk
      omega
    rw [alphaCycle, this, map_zero, map_zero]
    exact Submodule.zero_mem _
  · exact alphaCycle_mem hn hk hq i

/-- The class `αᵢ = [gⁱ ∂Δ]` in `H̃_{2l}(N(n, k); ℤ)`. -/
def alphaClass (h : k * (l + 1) = l * n) (i : ℤ) : RedHom ℤ (nerveFaces n k) (2 * l) :=
  homClass ℤ _ _ ⟨alphaCycle n k l i, alphaCycle_mem_of_regime h i⟩

/-- The pairing with the cocycle `β̃ g^{-s}`. -/
def betaFunctional (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n) (s : ℤ) :
    RedHom ℤ (nerveFaces n k) (2 * l) →ₗ[ℤ] ℤ :=
  (RedHom.pairing (isCocycle_betaCochain (q := n - k) (by omega) (regime_eq h hk).2.1
    (regime_eq h hk).2.2)).comp
    (RedHom.map (rot_injective (-s)) (fun _ hs => image_rot_mem (-s) hs) (2 * l))

theorem betaFunctional_alphaClass (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n) (s i : ℤ) :
    betaFunctional h hk s (alphaClass h i) = betaPair n k l (i - s) := by
  rw [betaFunctional, LinearMap.comp_apply, alphaClass, RedHom.map_homClass,
    RedHom.pairing_homClass, betaPair]
  change pair ℤ _ (chainMap ℤ (rot n (-s)) (alphaCycle n k l i)) =
    pair ℤ _ (alphaCycle n k l (i - s))
  rw [alphaCycle, alphaCycle, chainMap_comp, rot_comp, neg_add_eq_sub]

/-- The dual classes `γᵢ = -∑_{s ≤ i} β̃ g^{-s}`. -/
def gammaFunctional (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n) (i : ℕ) :
    RedHom ℤ (nerveFaces n k) (2 * l) →ₗ[ℤ] ℤ :=
  -∑ s ∈ range (i + 1), betaFunctional h hk s

theorem gammaFunctional_alphaClass (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n) {i j : ℕ}
    (hi : i + 2 ≤ n - k) (hj : j + 1 ≤ n - k) :
    gammaFunctional h hk i (alphaClass h j) =
      if j = n - k - 1 then -1 else if i = j then 1 else 0 := by
  obtain ⟨hn', hk', hq⟩ := regime_eq h hk
  have hn : n = k + (n - k) := by omega
  simp only [gammaFunctional, LinearMap.neg_apply, LinearMap.sum_apply,
    betaFunctional_alphaClass]
  have : ∀ s ∈ range (i + 1), betaPair n k l ((j : ℤ) - (s : ℕ)) =
      (if s = j then -1 else 0) + (if s = j + 1 then 1 else 0) +
        (if s = 0 then (if j = n - k - 1 then 1 else 0) else 0) := by
    intro s hs
    rw [mem_range] at hs
    rw [betaPair_eq hn hk' hq (by omega) (by omega)]
    split_ifs <;> omega
  rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [mem_range]
  split_ifs <;> omega

/-- For `l ≥ 1`, `H̃_{2l}(N(n, k); ℤ) ≅ ℤ^{n-k-1}`: Theorem 3.6, simplicial homology as singular
homology of the realization, and the homology of a wedge of spheres. -/
theorem nonempty_redHom_linearEquiv {l : ℕ} (h : k * (l + 1 + 1) = (l + 1) * n) :
    Nonempty (RedHom ℤ (nerveFaces n k) (2 * l + 1 + 1) ≃ₗ[ℤ] (Fin (n - k - 1) → ℤ)) := by
  obtain ⟨e⟩ := theorem_3_6_even (n := n) (k := k) (l + 1) h
  have e₄ : ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (2 * l + 1 + 1)).obj
      (TopCat.sphereBouquet (n - k - 1) (2 * (l + 1))) : Type) ≃ₗ[ℤ] (Fin (n - k - 1) → ℤ) := by
    rw [TopCat.sphereBouquet_def]
    exact (TopCat.reducedSingularHomologySphereWedgeLinearEquiv (K := ℤ)
      (fun _ : Fin (n - k - 1) => 2 * (l + 1)) (2 * l + 1 + 1)).trans
      ((Finsupp.linearEquivFunOnFinite ℤ ℤ _).trans
        (LinearEquiv.funCongrLeft ℤ ℤ (Equiv.subtypeUnivEquiv fun _ => by ring).symm))
  exact ⟨(redHomSingularLinearEquiv (nerveComplex n k) ℤ (2 * l + 1)).trans
    ((e.singularHomologyIso (ModuleCat.of ℤ ℤ) (2 * l + 1 + 1)).toLinearEquiv.trans
    ((((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (2 * l + 1)).app
      (TopCat.sphereBouquet (n - k - 1) (2 * (l + 1)))).symm.toLinearEquiv).trans e₄))⟩

/-- For `l = 0` (so `k = 0` and `N(n, 0)` is `n` points), `gⁱ ∂Δ = [i + 1] - [i]`. -/
theorem alphaCycle_zero (hn : 2 ≤ n) (i : ℕ) :
    alphaCycle n 0 0 i = single {((i : ℕ) : Fin n) + 1} 1 - single {((i : ℕ) : Fin n)} 1 := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.one_mod_eq_one.2 (by omega)]
  have hne : ((i : ℕ) : Fin n) ≠ (i : Fin n) + 1 := by
    intro h
    have h' : (0 : Fin n) = 1 := by
      have := congrArg (fun x => x - ((i : ℕ) : Fin n)) h
      simpa using this
    have := congrArg Fin.val h'
    rw [Fin.val_zero, h1] at this
    omega
  have hlist : (deltaList n 0 0).map (rot n i) = [(i : Fin n), (i : Fin n) + 1] := by
    simp only [deltaList, deltaPairs, zero_add, List.range_one, List.map_cons, List.map_nil,
      zero_mul, Nat.cast_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, rot_apply,
      Int.cast_natCast, Nat.cast_one, add_comm (1 : Fin n)]
  rw [alphaCycle_eq, hlist, bd_oriented ℤ (by simpa using hne)]
  simp [Finset.sum_range_succ, oriented_of_pairwise, sub_eq_add_neg, add_comm]

/-- For `l = 0`, the classes `[i + 1] - [i]`, `i < n - 1`, span `H̃₀(N(n, 0); ℤ)`: every
reduced `0`-cycle is a combination of the cycles `[i + 1] - [i]`. -/
theorem mem_span_alphaCycle_zero (hn : 2 ≤ n) {z : Finset (Fin n) →₀ ℤ}
    (hz : z ∈ cycles ℤ (nerveFaces n 0) 0) :
    z ∈ Submodule.span ℤ (Set.range fun i : Fin (n - 1) => alphaCycle n 0 0 (i : ℕ)) := by
  classical
  set W := Submodule.span ℤ (Set.range fun i : Fin (n - 1) => alphaCycle n 0 0 (i : ℕ))
  have hstep : ∀ v : ℕ, v < n → single {((v : ℕ) : Fin n)} 1 - single {0} 1 ∈ W := by
    intro v hv
    induction v with
    | zero => simp
    | succ v ih =>
      have : alphaCycle n 0 0 (v : ℕ) ∈ W := Submodule.subset_span ⟨⟨v, by omega⟩, rfl⟩
      rw [alphaCycle_zero hn] at this
      convert W.add_mem this (ih (by omega)) using 1
      push_cast
      abel
  have hW : ∀ x : Fin n, single {x} 1 - single {0} 1 ∈ W := fun x => by
    simpa using hstep x.val x.isLt
  have hsupp : ∀ s ∈ z.support, ∃ x, s = {x} := fun s hs =>
    Finset.card_eq_one.1 (hz.1 hs).2
  have hsum : ∑ s ∈ z.support, z s = 0 := by
    have h := congrArg (fun c : Finset (Fin n) →₀ ℤ => c ∅) hz.2
    simp only [bd, linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at h
    rw [← h]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨x, rfl⟩ := hsupp s hs
    simp [bdFace_apply, sgn, pos, Finset.filter_singleton]
  have hz' : z = ∑ s ∈ z.support, z s • (single s 1 - single {0} 1) := by
    simp only [smul_sub, sum_sub_distrib, smul_single_one]
    rw [← Finsupp.single_finsetSum, hsum, single_zero, sub_zero]
    exact (Finsupp.sum_single z).symm
  rw [hz']
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  obtain ⟨x, rfl⟩ := hsupp s hs
  exact hW x

theorem gammaFunctional_alphaClass_of_lt (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n)
    (i j : Fin (n - k - 1)) :
    gammaFunctional h hk i (alphaClass h (j : ℕ)) = if i = j then 1 else 0 := by
  rw [gammaFunctional_alphaClass h hk (by omega) (by omega)]
  simp only [show ¬((j : ℕ) = n - k - 1) by omega, ite_false, Fin.val_inj]

/-- **Proposition 6.1** of arXiv:1410.4336. Suppose `k/n = l/(l+1)` for some `l ≥ 0`, and
`k ≤ n - 2`. Then the classes `α₀, …, α_{n-k-2}` (`αᵢ = [gⁱ ∂Δ]`, `alphaClass`) form a basis of
`H̃_{2l}(N(n, k); ℤ) = ℤ^{n-k-1}`, and `∑_{i=0}^{n-k-1} αᵢ = 0`. -/
theorem proposition_6_1 (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n) :
    LinearIndependent ℤ (fun i : Fin (n - k - 1) => alphaClass h (i : ℕ)) ∧
      Submodule.span ℤ (Set.range fun i : Fin (n - k - 1) => alphaClass h (i : ℕ)) = ⊤ ∧
      Nonempty (RedHom ℤ (nerveFaces n k) (2 * l) ≃ₗ[ℤ] (Fin (n - k - 1) → ℤ)) ∧
      ∑ i ∈ range (n - k), alphaClass h (i : ℕ) = 0 := by
  obtain ⟨hn', hk', hq⟩ := regime_eq h hk
  have hdual := gammaFunctional_alphaClass_of_lt h hk
  have hli := TopComb.linearIndependent_of_dual _ _ hdual
  have hspan : Submodule.span ℤ (Set.range fun i : Fin (n - k - 1) => alphaClass h (i : ℕ)) =
      ⊤ := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · -- `l = 0`: a direct computation in degree `0`
      have hk0 : k = 0 := by simpa using h
      subst hk0
      rw [eq_top_iff]
      rintro x -
      obtain ⟨z, rfl⟩ := homClass_surjective _ x
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
        (mem_span_alphaCycle_zero (by omega) z.2)
      have : z = ∑ i, c i • (⟨alphaCycle n 0 0 ((i : Fin (n - 1)) : ℕ),
          alphaCycle_mem_of_regime h _⟩ :
            cycles ℤ (nerveFaces n 0) (2 * 0)) := by
        apply Subtype.ext
        rw [← hc]
        simp
      rw [this, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      obtain ⟨e⟩ := nonempty_redHom_linearEquiv (n := n) (k := k) (l := l') h
      exact TopComb.span_eq_top_of_dual e _ _ hdual
  refine ⟨hli, hspan, ⟨(Module.Basis.mk hli hspan.ge).equivFun⟩, ?_⟩
  -- the sum vanishes against every `γₜ`, hence is zero
  set x := ∑ i ∈ range (n - k), alphaClass h (i : ℕ)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
    (hspan.ge (Submodule.mem_top (x := x)))
  have hct : ∀ t : Fin (n - k - 1), c t = 0 := by
    intro t
    have h1 : gammaFunctional h hk t x = c t := by
      rw [← hc, map_sum]
      simp only [map_smul, hdual, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    have h2 : gammaFunctional h hk t x = 0 := by
      simp only [x, map_sum]
      have hr : range (n - k) = range (n - k - 1 + 1) := by congr 1; omega
      rw [hr, sum_range_succ]
      rw [gammaFunctional_alphaClass h hk (by omega) (by omega)]
      rw [sum_congr rfl fun j hj => gammaFunctional_alphaClass h hk (j := j) (i := t)
        (by omega) (by rw [mem_range] at hj; omega)]
      have : ∀ j ∈ range (n - k - 1), (if j = n - k - 1 then (-1 : ℤ) else if (t : ℕ) = j then 1
          else 0) = if (t : ℕ) = j then 1 else 0 := fun j hj => by
        rw [mem_range] at hj
        simp only [show ¬(j = n - k - 1) by omega, ite_false]
      rw [sum_congr rfl this, Finset.sum_ite_eq]
      simp [t.2]
    rw [← h1, h2]
  rw [← hc]
  simp [hct]

end NerveArcs
