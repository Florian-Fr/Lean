module

public import TopComb.Index.Invariants
public import TopComb.Index.GroupGenus
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

/-!
# The genus of a ℤ/2-space

The genus of Krasnosel'skii and Schwarz of a space `X` with a free involution is the least `n`
such that the orbit space `X/ℤ₂` is covered by `n` open sets over each of which the double cover
`X → X/ℤ₂` is trivial. Over an open set `U` of the orbit space the double cover is trivial exactly
when its preimage is `V ⊔ (-1) • V` for an open set `V` of `X` disjoint from `(-1) • V`; so the
definition here is stated in `X`, without the orbit space:

* `Z2.GenusLE X n` (`g X ≤ n`): there are `n` open sets `V i` with `V i ∩ (-1) • V i = ∅` whose
  translates `V i ∪ (-1) • V i` cover `X`;
* `Z2.genus X : ℕ∞`, the least such `n` (`⊤` if there is none); `g(∅) = 0`. It is the Schwarz
  genus of the two-element group `ℤˣ` (`GroupGenus.genusLE_z2_iff`), whose general facts give
  the monotonicity and the value at `0`.

**The genus is the index plus one** (relation R11 of the Catalogue of Topological Bounds):

* `Z2.IndexLE.genusLE`: an odd map `u : X → S^d` gives `g X ≤ d + 1`, by the sets
  `{x | u(x)ᵢ > 0}`;
* `Z2.GenusLE.indexLE`: conversely, for a normal space `X`, `g X ≤ d + 1` gives an odd map
  `X → S^d`. A partition of unity `ρ` subordinate to the cover by the sets `V i` and `(-1) • V i`
  gives the odd coordinates `ρ_{i,+}(x) + ρ_{i,-}(-x) - ρ_{i,+}(-x) - ρ_{i,-}(x)`, which do not
  vanish together;
* `Z2.genusLE_succ_iff`, `Z2.genus_le_succ_iff` and `Z2.genus_eq_succ_iff`:
  `g X ≤ d + 1 ↔ ind X ≤ d` and `g X = d + 1 ↔ ind X = d`.

M. A. Krasnosel'skii, *Topological methods in the theory of nonlinear integral equations*
(1956); A. S. Schwarz, *The genus of a fiber space*, Amer. Math. Soc. Transl. (2) 55 (1966). The
equality `g X = ind X + 1` holds whenever `X/ℤ₂` is paracompact; here `X` is assumed normal, which
holds for metrizable spaces and for compact Hausdorff spaces.
-/

noncomputable section
open Set Topology

namespace TopComb.Z2

variable (X : Type*) [TopologicalSpace X] [MulAction ℤˣ X]

/-- `g X ≤ n`: `X` is covered by the sets `V i ∪ (-1) • V i` of `n` open sets `V i` with
`V i ∩ (-1) • V i = ∅`. Equivalently, the orbit space `X/ℤ₂` is covered by `n` open sets over each
of which the double cover `X → X/ℤ₂` is trivial. -/
def GenusLE (n : ℕ) : Prop :=
  ∃ V : Fin n → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i x, x ∈ V i → (-1 : ℤˣ) • x ∉ V i) ∧
    ∀ x, ∃ i, x ∈ V i ∨ (-1 : ℤˣ) • x ∈ V i

/-- The genus of Krasnosel'skii and Schwarz: the least `n` with `g X ≤ n`, `⊤` if there is none. -/
def genus : ℕ∞ := ⨅ (n : ℕ) (_ : GenusLE X n), (n : ℕ∞)

variable {X}

/-- The open-slice definition of Schwarz genus (arXiv:1211.5003, Definition 2.1), for the
two-element group, is the open-set definition of the genus of an involution. -/
theorem _root_.TopComb.GroupGenus.genusLE_z2_iff {n : ℕ} :
    GroupGenus.GenusLE ℤˣ X n ↔ GenusLE X n := by
  constructor
  · rintro ⟨V, hs, hc⟩
    refine ⟨V, fun i => (hs i).1, fun i x hx hnx => ?_, fun x => ?_⟩
    · have hbad := (hs i).2 (-1) x hx hnx
      norm_num at hbad
    · obtain ⟨i, g, hx⟩ := hc x
      rcases Int.units_eq_one_or g with hg | hg
      · exact ⟨i, Or.inl (by simpa [hg] using hx)⟩
      · exact ⟨i, Or.inr (by simpa [hg] using hx)⟩
  · rintro ⟨V, ho, hd, hc⟩
    refine ⟨V, fun i => ⟨ho i, fun g x hx hgx => ?_⟩, fun x => ?_⟩
    · rcases Int.units_eq_one_or g with hg | hg
      · exact hg
      · exact (hd i x hx (by simpa [hg] using hgx)).elim
    · obtain ⟨i, hx | hx⟩ := hc x
      · exact ⟨i, 1, by simpa using hx⟩
      · exact ⟨i, -1, hx⟩

theorem GenusLE.mono {m n : ℕ} (h : GenusLE X m) (hmn : m ≤ n) : GenusLE X n :=
  GroupGenus.genusLE_z2_iff.1 ((GroupGenus.genusLE_z2_iff.2 h).mono hmn)

theorem genusLE_zero_iff : GenusLE X 0 ↔ IsEmpty X :=
  GroupGenus.genusLE_z2_iff.symm.trans GroupGenus.genusLE_zero_iff

theorem genus_le_iff {n : ℕ} : genus X ≤ n ↔ GenusLE X n := by
  have h : GroupGenus.genus ℤˣ X = genus X := by
    simp only [GroupGenus.genus, genus, GroupGenus.genusLE_z2_iff]
  rw [← h, GroupGenus.genus_le_iff, GroupGenus.genusLE_z2_iff]

theorem genus_eq_top_iff : genus X = ⊤ ↔ ∀ n, ¬ GenusLE X n := by
  refine ⟨fun h n hn => ?_, fun h => ?_⟩
  · have := genus_le_iff.mpr hn
    rw [h] at this
    exact ENat.natCast_ne_top n (top_le_iff.mp this)
  · exact iInf₂_eq_top.mpr fun n hn => (h n hn).elim

theorem genus_eq_zero_iff : genus X = 0 ↔ IsEmpty X := by
  rw [← genusLE_zero_iff, ← genus_le_iff, Nat.cast_zero, nonpos_iff_eq_zero]

/-! ### The genus and the index -/

/-- **An odd map to `S^d` gives `g X ≤ d + 1`**: the sets `{x | u(x)ᵢ > 0}` of an odd map
`u : X → S^d` are open, disjoint from their images under `-1`, and cover `X` together with these
images. -/
theorem IndexLE.genusLE {d : ℕ} (h : IndexLE X d) : GenusLE X (d + 1) := by
  obtain ⟨u, hu, ho⟩ := h
  have hcoord (i : Fin (d + 1)) : Continuous fun x => u x i :=
    (PiLp.continuous_apply 2 _ i).comp u.continuous
  have hneg (i : Fin (d + 1)) (x : X) : u ((-1 : ℤˣ) • x) i = -u x i := by rw [ho x]; rfl
  refine ⟨fun i => {x | 0 < u x i}, fun i => isOpen_lt continuous_const (hcoord i),
    fun i x hx hx' => ?_, fun x => ?_⟩
  · simp only [mem_ofPred_eq, hneg] at hx hx'
    linarith
  · have hne : u x ≠ 0 := fun h0 => by simpa [h0] using hu x
    obtain ⟨i, hi⟩ : ∃ i, u x i ≠ 0 := by
      by_contra! h0
      exact hne (PiLp.ext fun i => by simpa using h0 i)
    rcases hi.lt_or_gt with hi | hi
    · exact ⟨i, Or.inr (by simp only [mem_ofPred_eq, hneg]; linarith)⟩
    · exact ⟨i, Or.inl hi⟩

/-- **`g X ≤ d + 1` gives an odd map to `S^d`**, for a normal space `X` with a continuous action.
A partition of unity `ρ` subordinate to the open cover by the sets `V i` and `(-1) • V i` gives the
odd coordinates `ρ_{i,+}(x) + ρ_{i,-}(-x) - ρ_{i,+}(-x) - ρ_{i,-}(x)`; at a point of `V i` with
`ρ_{i,+} > 0` the coordinate `i` is positive, at a point of `(-1) • V i` with `ρ_{i,-} > 0` it is
negative. -/
theorem GenusLE.indexLE [NormalSpace X] [ContinuousConstSMul ℤˣ X] {d : ℕ}
    (h : GenusLE X (d + 1)) : IndexLE X d := by
  obtain ⟨V, ho, hd, hc⟩ := h
  let n : X → X := fun x => (-1 : ℤˣ) • x
  have hn : Continuous n := continuous_const_smul _
  have hnn (x : X) : n (n x) = x := by simp [n, smul_smul]
  let U : Fin (d + 1) × Bool → Set X := fun p => if p.2 then V p.1 else n ⁻¹' V p.1
  have hUo (p : Fin (d + 1) × Bool) : IsOpen (U p) := by
    rcases p with ⟨i, _ | _⟩
    exacts [(ho i).preimage hn, ho i]
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U hUo
    (locallyFinite_of_finite U) (fun x _ => by
      obtain ⟨i, hi | hi⟩ := hc x
      exacts [mem_iUnion.mpr ⟨(i, true), hi⟩, mem_iUnion.mpr ⟨(i, false), hi⟩])
  have hsupp (p : Fin (d + 1) × Bool) (x : X) (hx : ρ p x ≠ 0) : x ∈ U p :=
    hρ p (subset_tsupport _ hx)
  let f : X → Fin (d + 1) → ℝ := fun x i =>
    ρ (i, true) x + ρ (i, false) (n x) - ρ (i, true) (n x) - ρ (i, false) x
  refine indexLE_of_coordinates (fun i x => f x i) (fun i => ?_) (fun i x => ?_) (fun x => ?_)
  · have := (ρ (i, true)).continuous
    have := (ρ (i, false)).continuous
    fun_prop
  · change f (n x) i = -f x i
    simp only [f, hnn]
    ring
  · obtain ⟨p, hp⟩ : ∃ p, ρ p x ≠ 0 := by
      by_contra! h0
      have h1 := ρ.sum_eq_one (mem_univ x)
      rw [finsum_eq_zero_of_forall_eq_zero h0] at h1
      exact zero_ne_one h1
    have hpos : 0 < ρ p x := lt_of_le_of_ne (ρ.nonneg p x) hp.symm
    have hU := hsupp p x hp
    have hzero (q : Fin (d + 1) × Bool) (y : X) (hy : y ∉ U q) : ρ q y = 0 := by
      by_contra hq
      exact hy (hsupp q y hq)
    obtain ⟨i, _ | _⟩ := p
    · -- `x ∈ (-1) • V i`: the coordinate `i` is negative
      have hx : n x ∈ V i := hU
      have h1 : ρ (i, true) x = 0 := hzero _ _ fun h' => hd i x h' hx
      have h2 : ρ (i, false) (n x) = 0 := hzero _ _ fun h' =>
        hd i x (by have h'' : n (n x) ∈ V i := h'; rwa [hnn] at h'') hx
      refine ⟨i, ne_of_lt ?_⟩
      have := (ρ.nonneg (i, true) (n x))
      simp only [f]
      linarith
    · -- `x ∈ V i`: the coordinate `i` is positive
      have hx : x ∈ V i := hU
      have h1 : ρ (i, true) (n x) = 0 := hzero _ _ fun h' => hd i x hx h'
      have h2 : ρ (i, false) x = 0 := hzero _ _ fun h' => hd i x hx h'
      refine ⟨i, ne_of_gt ?_⟩
      have := (ρ.nonneg (i, false) (n x))
      simp only [f]
      linarith

/-- **R11: `g X ≤ d + 1` if and only if `ind X ≤ d`**, for a normal space with a continuous
action. -/
theorem genusLE_succ_iff [NormalSpace X] [ContinuousConstSMul ℤˣ X] {d : ℕ} :
    GenusLE X (d + 1) ↔ IndexLE X d :=
  ⟨GenusLE.indexLE, IndexLE.genusLE⟩

/-- **R11 in numerical form**: `g X ≤ d + 1 ↔ ind X ≤ d`. -/
theorem genus_le_succ_iff [NormalSpace X] [ContinuousConstSMul ℤˣ X] {d : ℕ} :
    genus X ≤ (d + 1 : ℕ) ↔ ind X ≤ d := by
  rw [genus_le_iff, genusLE_succ_iff, ind_le_iff]

/-- **R11: the genus is the index plus one**: `g X = d + 1 ↔ ind X = d`, for a normal space with
a continuous action (Krasnosel'skii, Schwarz). -/
theorem genus_eq_succ_iff [NormalSpace X] [ContinuousConstSMul ℤˣ X] {d : ℕ} :
    genus X = (d + 1 : ℕ) ↔ ind X = d := by
  have key : genus X = (d + 1 : ℕ) ↔ GenusLE X (d + 1) ∧ ¬ GenusLE X d := by
    rw [← genus_le_iff, ← genus_le_iff, not_le]
    constructor
    · intro h
      rw [h]
      exact ⟨le_rfl, by exact_mod_cast Nat.lt_succ_self d⟩
    · rintro ⟨h₁, h₂⟩
      refine le_antisymm h₁ ?_
      exact Order.add_one_le_of_lt h₂
  rw [key, genusLE_succ_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine le_antisymm (ind_le_iff.mpr h₁) (natCast_le_ind_iff.mpr ⟨?_, fun k hk hi => ?_⟩)
    · by_contra he
      exact h₂ (genusLE_zero_iff.mpr (not_nonempty_iff.mp he) |>.mono (Nat.zero_le d))
    · exact h₂ ((genusLE_succ_iff.mpr hi).mono (by omega))
  · intro h
    refine ⟨ind_le_iff.mp h.le, fun hg => ?_⟩
    rcases d with _ | e
    · have := ind_eq_bot_iff.mpr (genusLE_zero_iff.mp hg)
      rw [h] at this
      exact WithBot.natCast_ne_bot 0 this
    · have := ind_le_iff.mpr (genusLE_succ_iff.mp hg)
      rw [h] at this
      exact absurd (WithBot.coe_le_coe.mp this) (by exact_mod_cast Nat.not_succ_le_self e)

end TopComb.Z2
