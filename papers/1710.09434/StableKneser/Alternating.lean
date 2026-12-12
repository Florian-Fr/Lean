import TopComb.Kneser.AlmostBounds
import TopComb.Kneser.Restriction

/-!
# Alternating unions of stable sets

The even and odd ranks of a set of `2ℓ` vertices give its two alternating `ℓ`-subsets.
For a set transversal to consecutive blocks of `r-1` vertices, each rank class is `r`-stable
when `r-1` divides the ground-set size. This gives Corollary 3.11 of arXiv:1710.09434.
-/

noncomputable section

open TopComb Finset

namespace StableKneser

/-- The even or odd ranks among `2ℓ` consecutive ranks. -/
def alternatingRankEmb (ℓ : ℕ) (ε : Fin 2) : Fin ℓ ↪ Fin (2*ℓ) where
  toFun i := ⟨2*i.val+ε.val, by have := i.isLt; have := ε.isLt; omega⟩
  inj' := by
    intro i j h
    have hval := congrArg Fin.val h
    change 2*i.val+ε.val = 2*j.val+ε.val at hval
    exact Fin.ext (by omega)

/-- The even-rank or odd-rank elements in the increasing enumeration of a set. -/
def alternatingClass {n ℓ : ℕ} (σ : Finset (Fin n)) (h : σ.card = 2*ℓ)
    (ε : Fin 2) : Finset (Fin n) :=
  (univ.map (alternatingRankEmb ℓ ε)).map (σ.orderEmbOfFin h).toEmbedding

/-- Each alternating class of a `2ℓ`-set has `ℓ` vertices. -/
theorem alternatingClass_card {n ℓ : ℕ} (σ : Finset (Fin n)) (h : σ.card = 2*ℓ)
    (ε : Fin 2) : (alternatingClass σ h ε).card = ℓ := by
  simp only [alternatingClass, card_map, card_univ, Fintype.card_fin]

/-- Every alternating class is contained in the original set. -/
theorem alternatingClass_subset {n ℓ : ℕ} (σ : Finset (Fin n)) (h : σ.card = 2*ℓ)
    (ε : Fin 2) : alternatingClass σ h ε ⊆ σ := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact σ.orderEmbOfFin_mem h i

/-- The two alternating classes are disjoint. -/
theorem alternatingClass_disjoint {n ℓ : ℕ} (σ : Finset (Fin n))
    (h : σ.card = 2*ℓ) : Disjoint (alternatingClass σ h 0) (alternatingClass σ h 1) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, hix⟩ := mem_map.mp hx
  obtain ⟨j, hj, hjx⟩ := mem_map.mp hy
  have hij : i = j := (σ.orderEmbOfFin h).injective (hix.trans hjx.symm)
  obtain ⟨a, _, ha⟩ := mem_map.mp hi
  obtain ⟨b, _, hb⟩ := mem_map.mp hj
  have he := congrArg Fin.val ((ha.trans hij).trans hb.symm)
  change 2*a.val+0 = 2*b.val+1 at he
  omega

/-- The alternating classes cover the original set. -/
theorem alternatingClass_union {n ℓ : ℕ} (σ : Finset (Fin n))
    (h : σ.card = 2*ℓ) : alternatingClass σ h 0 ∪ alternatingClass σ h 1 = σ := by
  apply eq_of_subset_of_card_le
  · exact union_subset (alternatingClass_subset σ h 0) (alternatingClass_subset σ h 1)
  · rw [card_union_of_disjoint (alternatingClass_disjoint σ h),
      alternatingClass_card, alternatingClass_card, h]
    omega

/-- A `2ℓ`-set is the alternating union of two `r`-stable `ℓ`-sets.
The family occurring in Corollary 3.11 of arXiv:1710.09434. -/
def IsAlternatingStableUnion {n : ℕ} (r ℓ : ℕ) (σ : Finset (Fin n)) : Prop :=
  ∃ h : σ.card = 2*ℓ, IsStable r (alternatingClass σ h 0) ∧
    IsStable r (alternatingClass σ h 1)

private theorem alternatingRanks_stable (ℓ : ℕ) (ε : Fin 2) :
    IsStable 2 (univ.map (alternatingRankEmb ℓ ε)) := by
  intro x hx y hy hxy
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  obtain ⟨j, _, rfl⟩ := mem_map.mp hy
  have hij : i ≠ j := fun h => hxy (congrArg (alternatingRankEmb ℓ ε) h)
  have hi := i.isLt
  have hj := j.isLt
  have he := ε.isLt
  change 2 ≤ (2*j.val+ε.val+2*ℓ-(2*i.val+ε.val)) % (2*ℓ)
  by_cases hlt : i.val < j.val
  · rw [show 2*j.val+ε.val+2*ℓ-(2*i.val+ε.val) =
        2*(j.val-i.val)+2*ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    omega
  · have hgt : j.val < i.val := by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The coloring by consecutive blocks of `b` vertices. -/
def consecutiveBlockColor {n : ℕ} (b : ℕ) (v : Fin n) : ℕ := v.val/b

/-- A consecutive block has at most `b` vertices. -/
theorem consecutiveBlockColor_card_le {n b : ℕ} (hb : 0 < b) (a : ℕ) :
    (univ.filter fun v : Fin n => consecutiveBlockColor b v = a).card ≤ b := by
  calc
    (univ.filter fun v : Fin n => consecutiveBlockColor b v = a).card ≤
        (Ico (a*b) ((a+1)*b)).card := by
      apply card_le_card_of_injOn Fin.val
      · intro v hv
        have hdiv : v.val/b = a := (mem_filter.mp hv).2
        simp only [coe_Ico, Set.mem_Ico]
        constructor
        · simpa only [hdiv] using Nat.div_mul_le_self v.val b
        · have hlt := Nat.lt_div_mul_add (a := v.val) hb
          rw [hdiv] at hlt
          simpa only [Nat.add_mul, Nat.one_mul] using hlt
      · exact Fin.val_injective.injOn
    _ = b := by rw [Nat.card_Ico, Nat.add_mul, Nat.one_mul]; omega

private def blockIndex {n b : ℕ} (hb : 0 < b) (hbn : b ∣ n) (v : Fin n) : Fin (n/b) :=
  ⟨v.val/b, (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.div_mul_cancel hbn]; exact v.isLt)⟩

private theorem stable_of_stable_blocks {n b : ℕ} (hb : 0 < b) (hbn : b ∣ n)
    {σ : Finset (Fin n)} (ht : IsTransversal (consecutiveBlockColor b) σ)
    (hs : IsStable 2 (σ.image (blockIndex hb hbn))) : IsStable (b+1) σ := by
  intro x hx y hy hxy
  have hneq : blockIndex hb hbn x ≠ blockIndex hb hbn y := by
    intro h
    exact hxy (ht hx hy (congrArg Fin.val h))
  have h := hs (blockIndex hb hbn x) (mem_image.mpr ⟨x, hx, rfl⟩)
    (blockIndex hb hbn y) (mem_image.mpr ⟨y, hy, rfl⟩) hneq
  have hxdiv := Nat.div_add_mod x.val b
  have hydiv := Nat.div_add_mod y.val b
  have hxmod := Nat.mod_lt x.val hb
  have hymod := Nat.mod_lt y.val hb
  have hnx : x.val/b < n/b := (blockIndex hb hbn x).isLt
  have hny : y.val/b < n/b := (blockIndex hb hbn y).isLt
  have hn : b*(n/b) = n := Nat.mul_div_cancel' hbn
  change 2 ≤ (y.val/b+n/b-x.val/b) % (n/b) at h
  have hne : x.val/b ≠ y.val/b := fun h => hneq (Fin.ext h)
  by_cases hlt : x.val/b < y.val/b
  · rw [show y.val/b+n/b-x.val/b = (y.val/b-x.val/b)+n/b by omega,
      Nat.add_mod_right] at h
    rw [Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt hny)] at h
    have hprod := Nat.mul_le_mul_left b (show x.val/b+2 ≤ y.val/b by omega)
    rw [Nat.mul_add, Nat.mul_two] at hprod
    have hxyval : x.val < y.val := by omega
    rw [show y.val+n-x.val = (y.val-x.val)+n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by have := y.isLt; omega)]
    omega
  · have hgt : y.val/b < x.val/b := by omega
    rw [Nat.mod_eq_of_lt (by omega)] at h
    have hprod := Nat.mul_le_mul_left b (show x.val/b+2 ≤ y.val/b+n/b by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_two, hn] at hprod
    have hxyval : y.val < x.val := by
      by_contra hnot
      have hdiv := Nat.div_le_div_right (show x.val ≤ y.val by omega) (c := b)
      omega
    rw [Nat.mod_eq_of_lt (by have := x.isLt; omega)]
    omega

/-- Block-transversal `2ℓ`-sets split into two alternating `r`-stable `ℓ`-sets.
The combinatorial observation preceding Corollary 3.11 of arXiv:1710.09434. -/
theorem isAlternatingStableUnion_of_transversal {n r ℓ : ℕ} (hr : 2 ≤ r)
    (hdiv : (r-1) ∣ n) {σ : Finset (Fin n)} (hcard : σ.card = 2*ℓ)
    (ht : IsTransversal (consecutiveBlockColor (r-1)) σ) :
    IsAlternatingStableUnion r ℓ σ := by
  have hb : 0 < r-1 := by omega
  let e := σ.orderEmbOfFin hcard
  have hmono : StrictMono (fun i => blockIndex hb hdiv (e i)) := by
    intro i j hij
    have hle : (e i).val/(r-1) ≤ (e j).val/(r-1) :=
      Nat.div_le_div_right (show (e i).val ≤ (e j).val from (e.strictMono hij).le)
    have hne : (e i).val/(r-1) ≠ (e j).val/(r-1) := by
      intro heq
      exact (ne_of_lt hij) (e.injective (ht (σ.orderEmbOfFin_mem hcard i)
        (σ.orderEmbOfFin_mem hcard j) heq))
    change (e i).val/(r-1) < (e j).val/(r-1)
    omega
  let eb := OrderEmbedding.ofStrictMono (fun i => blockIndex hb hdiv (e i)) hmono
  have hstable (ε : Fin 2) : IsStable r (alternatingClass σ hcard ε) := by
    have hblocks := (alternatingRanks_stable ℓ ε).map_orderEmbedding eb
    have himage : IsStable 2 ((alternatingClass σ hcard ε).image (blockIndex hb hdiv)) := by
      simpa [alternatingClass, eb, e, map_eq_image, image_image, Function.comp_def] using hblocks
    have h := stable_of_stable_blocks hb hdiv (ht.mono (alternatingClass_subset σ hcard ε))
      himage
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using h
  exact ⟨hcard, hstable 0, hstable 1⟩

/-- Corollary 3.11 of arXiv:1710.09434: almost stable sets that are alternating unions
of two `r`-stable sets have the Alon–Frankl–Lovász chromatic number. -/
theorem familyChromatic_alternating_stable_kSets {n r ℓ : ℕ} (hr : r.Prime)
    (hℓ : 1 ≤ ℓ) (hn : r*(2*ℓ) ≤ n) (hdiv : (r-1) ∣ n) :
    familyChromatic r {σ | σ ∈ kSets n (2*ℓ) ∧ IsAlmostStable σ ∧
      IsAlternatingStableUnion r ℓ σ} = (n-r*(2*ℓ-1)+r-2)/(r-1) := by
  have hk : 1 ≤ 2*ℓ := by omega
  have hb : 0 < r-1 := by have := hr.two_le; omega
  have hχ := familyChromatic_almost_transversal_kSets hr hk hn
    (consecutiveBlockColor (r-1)) (consecutiveBlockColor_card_le hb)
  refine familyChromatic_eq_of_subset_kSets hr.two_le hk hn ?_ ?_
  · exact fun _ hσ => hσ.1
  intro c hc hcolor
  have hcol : FamilyColorable r c {σ | σ ∈ kSets n (2*ℓ) ∧ IsAlmostStable σ ∧
      IsTransversal (consecutiveBlockColor (r-1)) σ} := hcolor.mono (by
    intro σ hσ
    exact ⟨hσ.1, hσ.2.1,
      isAlternatingStableUnion_of_transversal hr.two_le hdiv hσ.1 hσ.2.2⟩)
  have hle := familyChromatic_le hcol
  rw [hχ] at hle
  have hceil := le_mul_ceil_div (a := n-r*(2*ℓ-1)) hb
  have he : n-r*(2*ℓ-1)+(r-1)-1 = n-r*(2*ℓ-1)+r-2 := by omega
  rw [he] at hceil
  have hmul := Nat.mul_le_mul_left (r-1) hle
  omega

end StableKneser
