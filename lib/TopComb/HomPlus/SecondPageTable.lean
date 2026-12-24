module

public import TopComb.HomPlus.ArcSigns
public import TopComb.HomPlus.SecondPage

/-!
# The entries of the second page

Let `X` be the complex of the cells of `Hom₊(C_m, K_n)` with proper support, and let `M` be an
`R`-module. This file determines the entries `E₂^{p,q}` of the spectral sequence of the filtration
of `X` by the support with coefficients in `M`, for `m, n ≥ 3`. Let
`ε = (-1)^{(m + t + 1) (n + 1)}`.

* `JoinComplex.nonempty_secondEntry_top`: `E₂^{m-t-1, t(n-2)} ≅ M / (1 - ε) M` for `0 < t`, `3 t <
  m`.
* `JoinComplex.nonempty_secondEntry_below`: `E₂^{m-t-2, t(n-2)}` is the kernel of `1 - ε` on `M`,
  for `0 < t`, `3 t < m`.
* `JoinComplex.nonempty_secondEntry_residue`: `E₂^{2t-1, t(n-2)} ≅ M³` for `3 t = m`.
* `JoinComplex.nonempty_secondEntry_zero_zero`, `JoinComplex.nonempty_secondEntry_last_zero`:
  `E₂^{0,0} ≅ M` and `E₂^{m-2,0} ≅ M` for `m ≥ 4`.
* `JoinComplex.subsingleton_secondEntry_of_row`, `JoinComplex.subsingleton_secondEntry_zero`,
  `JoinComplex.subsingleton_secondEntry_of_not_dvd`: all other entries are zero.

The proof uses reduced functions on the arc pictures (`JoinComplex.IsReduced`). These are determined
by their values on the critical pictures (`JoinComplex.IsReduced.ext`), and
`JoinComplex.arcD_topPicture` is the coboundary between the two critical pictures of a row.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 20.21, p. 367, and
  Subsection 20.6.3 with Table 20.1, pp. 371–373.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

/-! ### Reduced cochains -/

section Reduced

variable {m : ℕ} [NeZero m] {n : ℕ} {M : Type} [AddCommGroup M] {p q t : ℕ}
  {b c z : ArcPicture m → M} {i j : ArcPicture m}

/-- A function on the arc pictures is reduced if it vanishes on the partners of the lower elements
of the matching. -/
def IsReduced (c : ArcPicture m → M) : Prop := ∀ a : ArcPicture m, a.IsLow → c a.up = 0

/-- Every cocycle is cohomologous to a reduced cocycle. -/
theorem exists_isReduced (hm : 3 ≤ m) (hn : 3 ≤ n) (hc : HasArcDegree m n M p q c)
    (hd : arcD m n M c = 0) : ∃ b z : ArcPicture m → M, HasArcSupport m n M p q b ∧
      HasArcDegree m n M p q z ∧ IsReduced z ∧ arcD m n M z = 0 ∧ c - z = arcD m n M b := by
  obtain ⟨b, hb, -, h⟩ := exists_sub_arcD hm hc
  refine ⟨b, c - arcD m n M b, hb, ?_, h, ?_, sub_sub_cancel _ _⟩
  · rcases p with _ | p
    · rwa [HasArcSupport.eq_zero hb, map_zero, sub_zero]
    · intro i hi
      rw [Pi.sub_apply, hc i hi, HasArcDegree.arcD (p := p) hb i hi, sub_zero]
  · rw [map_sub, hd, zero_sub, neg_eq_zero]
    rcases p with _ | p
    · rw [HasArcSupport.eq_zero hb, map_zero, map_zero]
    · exact HasArcDegree.arcD_arcD (p := p) hm hn hb

/-- A reduced coboundary is the coboundary of a reduced function. -/
theorem exists_isReduced_arcD (hm : 3 ≤ m) (hn : 3 ≤ n) (hb : HasArcSupport m n M p q b) :
    ∃ b' : ArcPicture m → M, HasArcSupport m n M p q b' ∧ IsReduced b' ∧
      arcD m n M b' = arcD m n M b := by
  rcases p with _ | p
  · rw [hb.eq_zero]
    exact ⟨0, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  · obtain ⟨g, hg, -, h⟩ := exists_sub_arcD (p := p) hm hb
    refine ⟨b - arcD m n M g, ?_, h, ?_⟩
    · rcases p with _ | p
      · rwa [HasArcSupport.eq_zero hg, map_zero, sub_zero]
      · intro i hi
        rw [Pi.sub_apply, hb i hi, HasArcDegree.arcD (p := p) hg i hi, sub_zero]
    · rw [map_sub, sub_eq_self]
      rcases p with _ | p
      · rw [HasArcSupport.eq_zero hg, map_zero, map_zero]
      · exact HasArcDegree.arcD_arcD (p := p) hm hn hg

/-- The values on the critical pictures can be prescribed for reduced functions with a reduced
coboundary. -/
theorem exists_extension (hm : 3 ≤ m) (hz : HasArcDegree m n M p q z)
    (hz' : ∀ i : ArcPicture m, ¬ i.IsCritical → z i = 0) :
    ∃ c : ArcPicture m → M, HasArcDegree m n M p q c ∧ IsReduced c ∧ IsReduced (arcD m n M c) ∧
      ∀ i : ArcPicture m, i.IsCritical → c i = z i := by
  obtain ⟨b, hb, hb', h⟩ := exists_sub_arcD hm hz.arcD
  refine ⟨z - b, fun i hi => ?_, fun a ha => ?_, fun a ha => ?_, fun i hi => ?_⟩
  · rw [Pi.sub_apply, hz i hi, hb i hi, sub_zero]
  · rw [Pi.sub_apply, hz' _ fun h => h.2 a ha rfl, hb' _ ha.not_isLow_up, sub_zero]
  · rw [map_sub]
    exact h a ha
  · rw [Pi.sub_apply, hb' i hi.1, sub_zero]

/-- A reduced function with a reduced coboundary is determined by its values on the critical
pictures. -/
theorem IsReduced.ext (hm : 3 ≤ m) (hc : IsReduced c) (hz : IsReduced z)
    (hc' : IsReduced (arcD m n M c)) (hz' : IsReduced (arcD m n M z))
    (h : ∀ i : ArcPicture m, i.IsCritical → c i = z i) : c = z := by
  refine sub_eq_zero.1 (eq_zero_of_arcD (n := n) hm (fun i hi => ?_) (fun a ha => ?_) fun a ha =>
      ?_)
  · rw [Pi.sub_apply, h i hi, sub_self]
  · rw [Pi.sub_apply, hc a ha, hz a ha, sub_zero]
  · rw [map_sub, Pi.sub_apply, hc' a ha, hz' a ha, sub_zero]

theorem isReduced_zero : IsReduced (0 : ArcPicture m → M) := fun _ _ => rfl

/-- An arc picture with `t` arcs has at most `m - t` vertices. -/
theorem ArcPicture.card_verts_add_card_reps_le (i : ArcPicture m) :
    #i.verts + #i.reps ≤ m := by
  have h₁ : Disjoint i.verts (i.reps.image (· - 1)) := by
    rw [disjoint_right]
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    exact (mem_leftEnds.1 (i.reps_subset hv)).2.1
  have h₂ := card_le_univ (i.verts ∪ i.reps.image (· - 1))
  rwa [card_union_of_disjoint h₁, card_image_of_injective _ sub_left_injective, Fintype.card_fin]
    at h₂

/-- A function on the arc pictures vanishes on the pictures that are not full if it vanishes on the
pictures without marked arcs and if, for the matching of the pictures that are not full, the
function and its coboundary vanish on the partners of the lower elements. -/
theorem eq_zero_of_not_isFull (hm : 3 ≤ m)
    (hc : ∀ a : ArcPicture m, a.IsLow → ¬ a.IsFull → c a.up = 0)
    (hc' : ∀ a : ArcPicture m, a.IsLow → ¬ a.IsFull → arcD m n M c a.up = 0)
    (h : ∀ i : ArcPicture m, i.reps = ∅ → c i = 0) (hi : ¬ i.IsFull) : c i = 0 := by
  classical
  let c' : ArcPicture m → M := fun i => if i.IsFull then 0 else c i
  suffices h' : c' = 0 by
    have := congrFun h' i
    rwa [show c' i = c i from ite_eq_right hi] at this
  refine eq_zero_of_matching (arcD m n M) (fun a => a.IsLow ∧ ¬ a.IsFull) ArcPicture.up
    ArcPicture.rank (matchSign n) (matchSign_mul_self n) (fun a ha c hc => ?_) (fun j hj => ?_)
    fun a ha => ?_
  · exact arcD_up hm a ha.1 c fun j hj => hc j (hj.imp_left fun h h' => h h'.1)
  · by_cases hjf : j.IsFull
    · exact ite_eq_left hjf
    refine (ite_eq_right hjf).trans ?_
    have hjl : ¬ j.IsLow := fun h => hj ⟨h, hjf⟩
    by_cases hjc : j.IsCritical
    · exact h j (hjc.of_not_isFull hjf).1
    · have : ∃ a : ArcPicture m, a.IsLow ∧ a.up = j := by
        by_contra h'
        exact hjc ⟨hjl, fun a ha h'' => h' ⟨a, ha, h''⟩⟩
      obtain ⟨a, ha, rfl⟩ := this
      exact hc a ha fun h => hjf (ha.isEnlargement.isFull h)
  · rw [← hc' a ha.1 ha.2, arcD_apply, arcD_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hif : i.IsFull
    · rw [arcIncidence_eq_zero fun w hw => ha.2 (ha.1.pivot_up.1.1 (hw.isFull hif)), zero_smul,
        zero_smul]
    · rw [show c' i = c i from ite_eq_right hif]

/-- In a row with marked arcs a reduced function with a reduced coboundary vanishes on the pictures
that are not full. -/
theorem IsReduced.eq_zero_of_not_isFull (hm : 3 ≤ m) (hc : IsReduced c)
    (hc' : IsReduced (arcD m n M c)) (h : ∀ i : ArcPicture m, i.reps = ∅ → c i = 0)
    (hi : ¬ i.IsFull) : c i = 0 :=
  JoinComplex.eq_zero_of_not_isFull hm (fun a ha _ => hc a ha) (fun a ha _ => hc' a ha) h hi

/-- **The coboundary between the two critical pictures** for `0 < t` and `3 t < m`: it is the
multiplication by `-(1 - (-1)^{(m + t + 1) (n + 1)})`. -/
theorem arcD_topPicture (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t) (ht : 3 * t < m)
    (hp : p + t + 2 = m) (hdeg : HasArcDegree m n M p (t * (n - 2)) c) (hc : IsReduced c)
    (hc' : IsReduced (arcD m n M c)) :
    arcD m n M c (topPicture hm h0 ht) =
      -((1 - (-1 : ℤ) ^ ((m + t + 1) * (n + 1))) • c (belowPicture hm h0 ht)) := by
  have hreps : ∀ {i : ArcPicture m}, #i.reps * (n - 2) = t * (n - 2) → #i.reps = t := fun h =>
    Nat.eq_of_mul_eq_mul_right (by omega) h
  set f := topPicture hm h0 ht with hf
  set e := belowPicture hm h0 ht with he
  have hfull : ∀ {i : ArcPicture m}, ¬ i.IsFull → c i = 0 := fun hi =>
    hc.eq_zero_of_not_isFull hm hc' (fun i hi => hdeg i fun h => by
      have := hreps h.2
      rw [hi, card_empty] at this
      omega) hi
  -- the weighted sum of the values of the coboundary
  have h₁ : ∑ j, arcWeight n j • arcD m n M c j = arcWeight n f • arcD m n M c f := by
    refine sum_eq_single f (fun j _ hj => ?_) fun h => (h (mem_univ _)).elim
    by_cases hj' : #j.verts = p + 1 + 1 ∧ #j.reps * (n - 2) = t * (n - 2)
    swap
    · rw [hdeg.arcD j hj', smul_zero]
    have hjt := hreps hj'.2
    have hjc : ¬ j.IsCritical := fun h => by
      rcases h.eq_or_eq hm h0 ht hjt with h | h
      · exact hj h
      · have := (card_belowPicture hm h0 ht).1
        rw [← h] at this
        omega
    have hjl : ¬ j.IsLow := fun h => by
      have h₂ := h.isEnlargement
      have h₃ := j.up.card_verts_add_card_reps_le
      rw [h₂.card_verts, h₂.2.2.2] at h₃
      omega
    have : ∃ a : ArcPicture m, a.IsLow ∧ a.up = j := by
      by_contra h'
      exact hjc ⟨hjl, fun a ha h'' => h' ⟨a, ha, h''⟩⟩
    obtain ⟨a, ha, rfl⟩ := this
    rw [hc' a ha, smul_zero]
  have h₂ : ∑ j, arcWeight n j • arcD m n M c j =
      (-(-1 : ℤ) ^ (n * (m + 1)) * (1 - (-1) ^ ((m + t + 1) * (n + 1)))) • c e := by
    simp only [arcD_apply, smul_sum, smul_smul]
    rw [sum_comm]
    simp only [← sum_smul]
    refine (sum_eq_single e (fun i _ hi => ?_) fun h => (h (mem_univ _)).elim).trans ?_
    · by_cases hi' : #i.verts = p + 1 ∧ #i.reps * (n - 2) = t * (n - 2)
      swap
      · rw [hdeg i hi', smul_zero]
      have hit := hreps hi'.2
      by_cases hif : i.IsFull
      swap
      · rw [hfull hif, smul_zero]
      rw [sum_arcWeight_mul_arcIncidence hm hn hif hit (by omega)]
      split_ifs with h
      swap
      · exact zero_smul _ _
      -- the pictures with the gap `{m - 1, 0}`
      have hic : ¬ i.IsCritical := fun h => by
        rcases h.eq_or_eq hm h0 ht hit with h | h
        · have := (card_topPicture hm h0 ht).1
          rw [← h] at this
          omega
        · exact hi h
      have hil : ¬ i.IsLow := fun hl => by
        obtain ⟨u, hu, hu', huS, -⟩ := hl.of_isFull hif
        obtain ⟨w, -, -, -, huniq⟩ := hif.exists_gap (by omega)
        have h₃ := huniq _ h.2 h.1
        have h₄ := huniq _ hl.1 (by rwa [hu', add_sub_cancel_right])
        refine (mem_movable.1 hu).2.1 ?_
        rw [h₃, ← h₄, hu', add_sub_cancel_right]
      have : ∃ a : ArcPicture m, a.IsLow ∧ a.up = i := by
        by_contra h'
        exact hic ⟨hil, fun a ha h'' => h' ⟨a, ha, h''⟩⟩
      obtain ⟨a, ha, rfl⟩ := this
      rw [hc a ha, smul_zero]
    · have h₃ := card_belowPicture hm h0 ht
      rw [sum_arcWeight_mul_arcIncidence hm hn (belowPicture_isFull hm h0 ht) h₃.2 (by omega),
        ite_eq_left]
      constructor
      · intro h
        exact (mem_criticalBelow.1 h).2 0 h0 (by rw [val_zero_sub_one (by omega)]; omega)
      · intro h
        exact (mem_criticalBelow.1 h).1 (by simp)
  have h₃ : arcWeight n f = (-1) ^ (n * (m + 1)) := ite_eq_left fun h =>
    mem_criticalTop.1 h 0 h0 (by rw [val_zero_sub_one (by omega)]; omega)
  rw [h₁, h₃] at h₂
  have h₄ := congrArg (fun x => (-1 : ℤ) ^ (n * (m + 1)) • x) h₂
  rw [neg_one_pow_smul_self, smul_smul, neg_mul, mul_neg, ← mul_assoc, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul, neg_smul] at h₄
  exact h₄

end Reduced

/-! ### The entries of the second page -/

section Entries

variable {m : ℕ} [NeZero m] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {p q t : ℕ}

/-- `E₂^{p,q} = 0` if there is no critical picture with `p + 1` vertices and `t` arcs, where
`t (n - 2) = q`. -/
theorem subsingleton_secondEntry (hm : 3 ≤ m) (hn : 3 ≤ n)
    (h : ∀ i : ArcPicture m, i.IsCritical → ¬ (#i.verts = p + 1 ∧ #i.reps * (n - 2) = q)) :
    Subsingleton (secondEntry m n R M p q) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_arcCocycles_secondEntry m n R M p q hm hn
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨⟨c, hc, hd⟩, rfl⟩ := hΦ y
  refine (hΦ' _).2 ?_
  obtain ⟨b, z, hb, hz, hz', hdz, h'⟩ := exists_isReduced hm hn hc hd
  have h0 : z = 0 := hz'.ext (n := n) hm isReduced_zero (by rw [hdz]; exact isReduced_zero)
    (by rw [map_zero]; exact isReduced_zero) fun i hi => hz i (h i hi)
  exact ⟨b, hb, by rw [← h', h0, sub_zero]⟩

variable (m n R M p q) in
/-- The reduced cocycles of degree `(p, q)`. -/
def reducedCocycles : Submodule R (ArcPicture m → M) where
  carrier := {c | HasArcDegree m n M p q c ∧ IsReduced c ∧ arcD m n M c = 0}
  zero_mem' := ⟨fun _ _ => rfl, isReduced_zero, map_zero _⟩
  add_mem' h h' := ⟨fun i hi => by rw [Pi.add_apply, h.1 i hi, h'.1 i hi, add_zero],
    fun a ha => by rw [Pi.add_apply, h.2.1 a ha, h'.2.1 a ha, add_zero], by
      rw [map_add, h.2.2, h'.2.2, add_zero]⟩
  smul_mem' r c h := ⟨fun i hi => by rw [Pi.smul_apply, h.1 i hi, smul_zero],
    fun a ha => by rw [Pi.smul_apply, h.2.1 a ha, smul_zero], by
      rw [arcD_smul, h.2.2, smul_zero]⟩

theorem mem_reducedCocycles {c : ArcPicture m → M} : c ∈ reducedCocycles m n R M p q ↔
    HasArcDegree m n M p q c ∧ IsReduced c ∧ arcD m n M c = 0 := Iff.rfl

/-- If there is no critical picture in the column before, then `E₂^{p,q}` is isomorphic to the
module of the reduced cocycles. -/
theorem nonempty_reducedCocycles_equiv (hm : 3 ≤ m) (hn : 3 ≤ n)
    (h : ∀ i : ArcPicture m, i.IsCritical → ¬ (#i.verts = p ∧ #i.reps * (n - 2) = q)) :
    Nonempty (reducedCocycles m n R M p q ≃ₗ[R] secondEntry m n R M p q) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_arcCocycles_secondEntry m n R M p q hm hn
  have hle : reducedCocycles m n R M p q ≤ arcCocycles m n R M p q := fun _ hc => ⟨hc.1, hc.2.2⟩
  refine ⟨LinearEquiv.ofBijective (Φ ∘ₗ Submodule.inclusion hle) ⟨?_, fun y => ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨c, hc, hc', hd⟩ h₀
    obtain ⟨b, hb, hbc⟩ := (hΦ' _).1 h₀
    obtain ⟨b', hb', hbr, hbb⟩ := exists_isReduced_arcD hm hn hb
    have h₁ : arcD m n M b' = c := hbb.trans hbc
    have h₂ : b' = 0 := hbr.ext (n := n) hm isReduced_zero (by rw [h₁]; exact hc')
      (by rw [map_zero]; exact isReduced_zero) fun i hi => hb' i (h i hi)
    refine Subtype.ext ?_
    change c = 0
    rw [← h₁, h₂, map_zero]
  · obtain ⟨⟨c, hc, hd⟩, rfl⟩ := hΦ y
    obtain ⟨b, z, hb, hz, hz', hdz, h'⟩ := exists_isReduced hm hn hc hd
    refine ⟨⟨z, hz, hz', hdz⟩, ?_⟩
    have h₁ : Φ (⟨c, hc, hd⟩ - ⟨z, hz, hdz⟩) = 0 := (hΦ' _).2 ⟨b, hb, h'.symm⟩
    rw [map_sub, sub_eq_zero] at h₁
    exact h₁.symm

/-- If the critical pictures of a row are not in neighbouring columns, then `E₂^{p,q}` is the module
of the functions on the critical pictures with `p + 1` vertices. -/
theorem nonempty_secondEntry_equiv_pi (hm : 3 ≤ m) (hn : 3 ≤ n) {ι : Type}
    (κ : ι → ArcPicture m) (hκ : Function.Injective κ)
    (hκ' : ∀ i : ArcPicture m, i.IsCritical ∧ #i.verts = p + 1 ∧ #i.reps * (n - 2) = q ↔
      ∃ k, κ k = i)
    (h : ∀ i : ArcPicture m, i.IsCritical → ¬ (#i.verts = p ∧ #i.reps * (n - 2) = q))
    (h' : ∀ i : ArcPicture m, i.IsCritical → ¬ (#i.verts = p + 2 ∧ #i.reps * (n - 2) = q)) :
    Nonempty (secondEntry m n R M p q ≃ₗ[R] (ι → M)) := by
  classical
  obtain ⟨e⟩ := nonempty_reducedCocycles_equiv (R := R) (M := M) hm hn h
  let r : reducedCocycles m n R M p q →ₗ[R] (ι → M) :=
    LinearMap.pi (fun k => LinearMap.proj (κ k)) ∘ₗ (reducedCocycles m n R M p q).subtype
  refine ⟨e.symm.trans (LinearEquiv.ofBijective r ⟨?_, fun x => ?_⟩)⟩
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨c, hc, hc', hd⟩ h₀
    refine Subtype.ext (hc'.ext (n := n) (z := (0 : ArcPicture m → M)) hm isReduced_zero
      (by rw [hd]; exact isReduced_zero) (by rw [map_zero]; exact isReduced_zero) fun i hi => ?_)
    by_cases hi' : #i.verts = p + 1 ∧ #i.reps * (n - 2) = q
    · obtain ⟨k, rfl⟩ := (hκ' i).1 ⟨hi, hi'⟩
      exact congrFun h₀ k
    · exact hc i hi'
  · let z : ArcPicture m → M := fun i => if hi : ∃ k, κ k = i then x hi.choose else 0
    have hz : ∀ i, (¬ ∃ k, κ k = i) → z i = 0 := fun i hi => dite_eq_right hi
    have hzκ : ∀ k, z (κ k) = x k := fun k => by
      have hk : ∃ k', κ k' = κ k := ⟨k, rfl⟩
      exact (dite_eq_left hk).trans (congrArg x (hκ hk.choose_spec))
    obtain ⟨c, hc, hcr, hcd, hcz⟩ := exists_extension (n := n) (z := z) hm
      (fun i hi => hz i fun hk => hi ((hκ' i).2 hk).2) fun i hi => hz i fun hk => hi ((hκ' i).2
          hk).1
    have hd : arcD m n M c = 0 := by
      refine hcd.ext (n := n) hm isReduced_zero (by rw [hc.arcD_arcD hm hn]; exact isReduced_zero)
        (by rw [map_zero]; exact isReduced_zero) fun i hi => hc.arcD i fun hi' => h' i hi hi'
    refine ⟨⟨c, hc, hcr, hd⟩, funext fun k => ?_⟩
    exact (hcz _ ((hκ' _).2 ⟨k, rfl⟩).1).trans (hzκ k)

/-! #### The rows with marked arcs -/

variable (R M m n t) in
/-- The multiplication by `1 - (-1)^{(m + t + 1) (n + 1)}` on `M`. This number is `0` or `2`. -/
def signDefect : M →ₗ[R] M := (1 - (-1 : R) ^ ((m + t + 1) * (n + 1))) • LinearMap.id

omit [NeZero m] in
theorem signDefect_apply (x : M) :
    signDefect m n R M t x = (1 - (-1 : ℤ) ^ ((m + t + 1) * (n + 1))) • x := by
  change (1 - (-1 : R) ^ ((m + t + 1) * (n + 1))) • x = _
  rw [← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

omit [NeZero m] in
theorem signDefect_of_even (h : Even ((m + t + 1) * (n + 1))) : signDefect m n R M t = 0 := by
  rw [signDefect, h.neg_one_pow, sub_self, zero_smul]

omit [NeZero m] in
theorem signDefect_of_odd (h : Odd ((m + t + 1) * (n + 1))) :
    signDefect m n R M t = (2 : R) • LinearMap.id := by
  rw [signDefect, h.neg_one_pow]
  norm_num

omit [NeZero m] in
theorem signDefect_of_two_eq_zero (h : (2 : R) = 0) : signDefect m n R M t = 0 := by
  rcases Nat.even_or_odd ((m + t + 1) * (n + 1)) with h' | h'
  · exact signDefect_of_even h'
  · rw [signDefect_of_odd h', h, zero_smul]

/-- The number of arcs of a picture in the row `t (n - 2)`. -/
theorem card_reps_eq (hn : 3 ≤ n) {i : ArcPicture m} (h : #i.reps * (n - 2) = t * (n - 2)) :
    #i.reps = t := Nat.eq_of_mul_eq_mul_right (by omega) h

/-- The functions with one value, at the picture `topPicture`, have the degree `(p, t (n - 2))` for
`p + t + 1 = m`. -/
theorem hasArcDegree_single_topPicture {M : Type} [AddCommGroup M] (hm : 3 ≤ m) (h0 : 0 < t)
    (ht : 3 * t < m) (hp : p + t + 1 = m) (x : M) :
    HasArcDegree m n M p (t * (n - 2)) (Pi.single (topPicture hm h0 ht) x) := fun i hi =>
  Pi.single_eq_of_ne (fun h => hi (by
    have hfv := card_topPicture hm h0 ht
    rw [h, hfv.1, hfv.2]
    omega)) _

/-- In the row `t (n - 2)` there are no pictures with more than `m - t` vertices. -/
theorem HasArcDegree.arcD_eq_zero_of_top {M : Type} [AddCommGroup M] {c : ArcPicture m → M}
    (hn : 3 ≤ n) (hp : p + t + 1 = m) (hc : HasArcDegree m n M p (t * (n - 2)) c) :
    JoinComplex.arcD m n M c = 0 := funext fun j => hc.arcD j fun h => by
  have h₁ := j.card_verts_add_card_reps_le
  rw [card_reps_eq hn h.2] at h₁
  omega

/-- A reduced function of degree `(p, t (n - 2))`, `p + t + 1 = m`, has only one value. -/
theorem IsReduced.eq_single_topPicture {M : Type} [AddCommGroup M] {c : ArcPicture m → M}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t) (ht : 3 * t < m) (hp : p + t + 1 = m)
    (hc : HasArcDegree m n M p (t * (n - 2)) c) (hcr : IsReduced c) :
    c = Pi.single (topPicture hm h0 ht) (c (topPicture hm h0 ht)) := by
  refine hcr.ext (n := n) hm (fun a ha => ?_) (by
    rw [hc.arcD_eq_zero_of_top hn hp]
    exact isReduced_zero) ?_ fun i hi => ?_
  · exact Pi.single_eq_of_ne (fun h => (topPicture_isCritical hm h0 ht).2 a ha h) _
  · rw [(hasArcDegree_single_topPicture hm h0 ht hp _).arcD_eq_zero_of_top hn hp]
    exact isReduced_zero
  · by_cases hif : i = topPicture hm h0 ht
    · rw [hif, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hif]
      refine hc i fun h => ?_
      rcases hi.eq_or_eq hm h0 ht (card_reps_eq hn h.2) with h | h
      · exact hif h
      · have := (card_belowPicture hm h0 ht).1
        rw [← h] at this
        omega

/-- Every function of degree `(p, t (n - 2))`, `p + t + 1 = m`, differs by a coboundary from a
function with only one value, at the picture `topPicture`. -/
theorem exists_sub_arcD_eq_single {M : Type} [AddCommGroup M] {c : ArcPicture m → M} (hm : 3 ≤ m)
    (hn : 3 ≤ n) (h0 : 0 < t) (ht : 3 * t < m) (hp : p + t + 1 = m)
    (hc : HasArcDegree m n M p (t * (n - 2)) c) :
    ∃ (b : ArcPicture m → M) (x : M), HasArcSupport m n M p (t * (n - 2)) b ∧
      c - arcD m n M b = Pi.single (topPicture hm h0 ht) x := by
  obtain ⟨b, z, hb, hz, hz', -, h⟩ := exists_isReduced hm hn hc (hc.arcD_eq_zero_of_top hn hp)
  have h' : c - arcD m n M b = z := by rw [← h, sub_sub_cancel]
  exact ⟨b, _, hb, h'.trans (hz'.eq_single_topPicture hm hn h0 ht hp hz)⟩

/-- The function with the value `x` at the picture `topPicture` is a coboundary if and only if `x`
is a multiple of `1 - (-1)^{(m + t + 1) (n + 1)}`. -/
theorem exists_arcD_eq_single_iff (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t) (ht : 3 * t < m)
    (hp : p + t + 1 = m) (x : M) :
    (∃ b : ArcPicture m → M, HasArcSupport m n M p (t * (n - 2)) b ∧
      arcD m n M b = Pi.single (topPicture hm h0 ht) x) ↔
        x ∈ LinearMap.range (signDefect m n R M t) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨b, hb, hbx⟩
    obtain ⟨b', hb', hbr, hbb⟩ := exists_isReduced_arcD hm hn hb
    have h₁ := arcD_topPicture (p := p') hm hn h0 ht (by omega) hb' hbr (by
      rw [hbb, hbx]
      exact fun a ha => Pi.single_eq_of_ne
        (fun h => (topPicture_isCritical hm h0 ht).2 a ha h) _)
    rw [hbb, hbx, Pi.single_eq_same] at h₁
    refine ⟨-b' (belowPicture hm h0 ht), ?_⟩
    rw [signDefect_apply, smul_neg, h₁]
  · rintro ⟨y, rfl⟩
    set e := belowPicture hm h0 ht with he
    have hev := card_belowPicture hm h0 ht
    obtain ⟨c, hc, hcr, hcd, hcz⟩ := exists_extension (n := n) (p := p') (q := t * (n - 2))
      (z := Pi.single e (-y)) hm
      (fun i hi => Pi.single_eq_of_ne (fun h => hi (by rw [h, hev.1, hev.2]; omega)) _)
      fun i hi => Pi.single_eq_of_ne
        (fun h => hi (by rw [h]; exact belowPicture_isCritical hm h0 ht)) _
    refine ⟨c, hc, ?_⟩
    rw [hcd.eq_single_topPicture hm hn h0 ht hp hc.arcD, arcD_topPicture (p := p') hm hn h0 ht
      (by omega) hc hcr hcd, hcz _ (belowPicture_isCritical hm h0 ht), Pi.single_eq_same, smul_neg,
      neg_neg, signDefect_apply]

/-- **The entry `E₂^{m - t - 1, t (n - 2)}` for `0 < t`, `3 t < m`** is the cokernel of the
multiplication by `1 - (-1)^{(m + t + 1) (n + 1)}`. -/
theorem nonempty_secondEntry_top (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t) (ht : 3 * t < m)
    (hp : p + t + 1 = m) :
    Nonempty (secondEntry m n R M p (t * (n - 2)) ≃ₗ[R]
      (M ⧸ LinearMap.range (signDefect m n R M t))) := by
  classical
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_arcCocycles_secondEntry m n R M p (t * (n - 2)) hm hn
  set f := topPicture hm h0 ht with hf
  have hsingle := hasArcDegree_single_topPicture (n := n) (M := M) hm h0 ht hp
  let δ : M →ₗ[R] arcCocycles m n R M p (t * (n - 2)) :=
    (LinearMap.single R (fun _ : ArcPicture m => M) f).codRestrict _ fun x =>
      ⟨hsingle x, (hsingle x).arcD_eq_zero_of_top hn hp⟩
  have hsurj : Function.Surjective (Φ ∘ₗ δ) := fun y => by
    obtain ⟨⟨c, hc, hd⟩, rfl⟩ := hΦ y
    obtain ⟨b, x, hb, h⟩ := exists_sub_arcD_eq_single hm hn h0 ht hp hc
    refine ⟨x, ?_⟩
    have h₁ : Φ (⟨c, hc, hd⟩ - δ x) = 0 := (hΦ' _).2 ⟨b, hb, by
      change arcD m n M b = c - Pi.single f x
      rw [← h, sub_sub_cancel]⟩
    rw [map_sub, sub_eq_zero] at h₁
    exact h₁.symm
  have hker : LinearMap.ker (Φ ∘ₗ δ) = LinearMap.range (signDefect m n R M t) := by
    ext x
    rw [LinearMap.mem_ker, ← exists_arcD_eq_single_iff hm hn h0 ht hp x]
    exact hΦ' _
  exact ⟨((Submodule.quotEquivOfEq _ _ hker).symm.trans
    ((Φ ∘ₗ δ).quotKerEquivOfSurjective hsurj)).symm⟩

/-- **The entry `E₂^{m - t - 2, t (n - 2)}` for `0 < t`, `3 t < m`** is the kernel of the
multiplication by `1 - (-1)^{(m + t + 1) (n + 1)}`. -/
theorem nonempty_secondEntry_below (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t) (ht : 3 * t < m)
    (hp : p + t + 2 = m) :
    Nonempty (secondEntry m n R M p (t * (n - 2)) ≃ₗ[R]
      LinearMap.ker (signDefect m n R M t)) := by
  classical
  set f := topPicture hm h0 ht with hf
  set e := belowPicture hm h0 ht with he
  have hfv : #f.verts = m - t ∧ #f.reps = t := card_topPicture hm h0 ht
  have hev : #e.verts = m - t - 1 ∧ #e.reps = t := card_belowPicture hm h0 ht
  have hcrit : ∀ i : ArcPicture m, i.IsCritical → #i.reps * (n - 2) = t * (n - 2) → i = f ∨ i = e :=
    fun i hi h => hi.eq_or_eq hm h0 ht (card_reps_eq hn h)
  obtain ⟨E⟩ := nonempty_reducedCocycles_equiv (R := R) (M := M) (p := p) (q := t * (n - 2)) hm hn
    fun i hi h => by
      have h₁ := h.1
      rcases hcrit i hi h.2 with h' | h' <;> rw [h'] at h₁ <;> omega
  let r : reducedCocycles m n R M p (t * (n - 2)) →ₗ[R] LinearMap.ker (signDefect m n R M t) :=
    (LinearMap.proj e ∘ₗ (reducedCocycles m n R M p (t * (n - 2))).subtype).codRestrict _
      fun c => by
        have h₁ := arcD_topPicture hm hn h0 ht hp c.2.1 c.2.2.1
          (by rw [c.2.2.2]; exact isReduced_zero)
        rw [c.2.2.2] at h₁
        rw [LinearMap.mem_ker, signDefect_apply]
        exact neg_eq_zero.1 h₁.symm
  refine ⟨E.symm.trans (LinearEquiv.ofBijective r ⟨?_, ?_⟩)⟩
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨c, hc, hc', hd⟩ h₀
    refine Subtype.ext (hc'.ext (n := n) (z := (0 : ArcPicture m → M)) hm isReduced_zero
      (by rw [hd]; exact isReduced_zero) (by rw [map_zero]; exact isReduced_zero) fun i hi => ?_)
    by_cases hi' : #i.verts = p + 1 ∧ #i.reps * (n - 2) = t * (n - 2)
    · rcases hcrit i hi hi'.2 with h | h
      · rw [h] at hi'
        omega
      · rw [h]
        exact congrArg Subtype.val h₀
    · exact hc i hi'
  · rintro ⟨x, hx⟩
    rw [LinearMap.mem_ker, signDefect_apply] at hx
    obtain ⟨c, hc, hcr, hcd, hcz⟩ := exists_extension (n := n) (p := p) (q := t * (n - 2))
      (z := Pi.single e x) hm
      (fun i hi => Pi.single_eq_of_ne (fun h => hi (by rw [h, hev.1, hev.2]; omega)) _)
      fun i hi => Pi.single_eq_of_ne
        (fun h => hi (by rw [h]; exact belowPicture_isCritical hm h0 ht)) _
    have hce : c e = x := (hcz e (belowPicture_isCritical hm h0 ht)).trans (Pi.single_eq_same _ _)
    have hd : arcD m n M c = 0 := by
      refine hcd.ext (n := n) hm isReduced_zero (by rw [hc.arcD_arcD hm hn]; exact isReduced_zero)
        (by rw [map_zero]; exact isReduced_zero) fun i hi => ?_
      by_cases hi' : #i.verts = p + 1 + 1 ∧ #i.reps * (n - 2) = t * (n - 2)
      · rcases hcrit i hi hi'.2 with h | h
        · rw [h, arcD_topPicture hm hn h0 ht hp hc hcr hcd, ← he, hce, hx, neg_zero]
          rfl
        · rw [h] at hi'
          omega
      · exact hc.arcD i hi'
    exact ⟨⟨c, hc, hcr, hd⟩, Subtype.ext hce⟩

/-- **The entry `E₂^{2 t - 1, t (n - 2)}` for `3 t = m`** is `M³`. -/
theorem nonempty_secondEntry_residue (hm : 3 ≤ m) (hn : 3 ≤ n) (ht : 3 * t = m)
    (hp : p + 1 = 2 * t) :
    Nonempty (secondEntry m n R M p (t * (n - 2)) ≃ₗ[R] (Fin 3 → M)) := by
  have key : ∀ i : ArcPicture m, i.IsCritical → #i.reps * (n - 2) = t * (n - 2) →
      ∃ r, i = residuePicture hm ⟨t, ht.symm⟩ r := fun i hi h => by
    have hit := card_reps_eq hn h
    have hif : i.IsFull := by
      by_contra h'
      rw [(hi.of_not_isFull h').1, card_empty] at hit
      omega
    exact hif.exists_eq_residuePicture hm (by omega)
  refine nonempty_secondEntry_equiv_pi hm hn (residuePicture hm ⟨t, ht.symm⟩)
    (residuePicture_injective hm _) (fun i => ⟨fun h => ?_, ?_⟩) (fun i hi h => ?_) fun i hi h => ?_
  · obtain ⟨r, hr⟩ := key i h.1 h.2.2
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, rfl⟩
    have h := card_residuePicture hm ht r
    exact ⟨residuePicture_isCritical hm _ r, by omega, by rw [h.2]⟩
  · obtain ⟨r, rfl⟩ := key i hi h.2
    have := card_residuePicture hm ht r
    omega
  · obtain ⟨r, rfl⟩ := key i hi h.2
    have := card_residuePicture hm ht r
    omega

/-- **The other entries of the rows with marked arcs are zero.** -/
theorem subsingleton_secondEntry_of_row (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t)
    (h₁ : 3 * t ≤ m → p + t + 1 ≠ m) (h₂ : 3 * t < m → p + t + 2 ≠ m) :
    Subsingleton (secondEntry m n R M p (t * (n - 2))) := by
  refine subsingleton_secondEntry hm hn fun i hi h => ?_
  have hit := card_reps_eq hn h.2
  have hif : i.IsFull := by
    by_contra h'
    rw [(hi.of_not_isFull h').1, card_empty] at hit
    omega
  have hle := hif.three_mul_le
  rcases Nat.lt_or_ge (3 * t) m with ht | ht
  · have h₃ := card_topPicture hm h0 ht
    have h₄ := card_belowPicture hm h0 ht
    rcases hi.eq_or_eq hm h0 ht hit with h' | h' <;> rw [h'] at h <;> omega
  · have := hif.card_le
    omega

/-- The rows `q` that are not a multiple of `n - 2` are zero. -/
theorem subsingleton_secondEntry_of_not_dvd (hm : 3 ≤ m) (hn : 3 ≤ n) (h : ¬ n - 2 ∣ q) :
    Subsingleton (secondEntry m n R M p q) :=
  subsingleton_secondEntry hm hn fun _ _ h' => h ⟨_, by rw [← h'.2, mul_comm]⟩

/-! #### The row `0` -/

omit [NeZero m] in
theorem compl_singleton_nonempty (hm : 2 ≤ m) (v : Fin m) : ({v}ᶜ : Finset (Fin m)).Nonempty := by
  rw [← card_pos, card_compl, card_singleton, Fintype.card_fin]
  omega

variable (m) in
/-- The arc picture with the vertex `0` and without marked arcs. -/
def pointPicture (hm : 2 ≤ m) : ArcPicture m :=
  ⟨({0}, ∅), singleton_nonempty 0, fun h => by
    have := congrArg card h
    rw [card_singleton, card_univ, Fintype.card_fin] at this
    omega, empty_subset _⟩

variable (m) in
/-- The arc picture with all vertices except `0` and without marked arcs. -/
def copointPicture (hm : 2 ≤ m) : ArcPicture m :=
  ⟨({0}ᶜ, ∅), compl_singleton_nonempty hm 0, fun h => by
    have := h ▸ mem_univ (0 : Fin m)
    exact mem_compl.1 this (mem_singleton_self 0), empty_subset _⟩

theorem card_pointPicture (hm : 2 ≤ m) : #(pointPicture m hm).verts = 1 := card_singleton 0

theorem card_copointPicture (hm : 2 ≤ m) : #(copointPicture m hm).verts = m - 1 := by
  change #({0}ᶜ : Finset (Fin m)) = _
  rw [card_compl, card_singleton, Fintype.card_fin]

/-- The critical pictures without marked arcs. -/
theorem isCritical_and_reps_iff (hm : 2 ≤ m) (hn : 3 ≤ n) (i : ArcPicture m) :
    i.IsCritical ∧ #i.reps * (n - 2) = 0 ↔ i = pointPicture m hm ∨ i = copointPicture m hm := by
  have h₁ : #i.reps * (n - 2) = 0 ↔ i.reps = ∅ := by
    rw [Nat.mul_eq_zero, card_eq_zero]
    exact or_iff_left (by omega)
  rw [h₁, ArcPicture.ext_iff', ArcPicture.ext_iff']
  constructor
  · rintro ⟨h, h'⟩
    have h₂ := (h.of_not_isFull fun hif => hif.reps_nonempty.ne_empty h').2
    exact h₂.imp (fun h => ⟨h, h'⟩) fun h => ⟨h, h'⟩
  · intro h
    have h' : i.reps = ∅ := h.elim (fun h => h.2) fun h => h.2
    exact ⟨ArcPicture.isCritical_of_reps_eq_empty h' (h.imp (fun h => h.1) fun h => h.1), h'⟩

/-- **The row `0`**: `E₂^{0,0} ≅ M` for `m ≥ 4`. -/
theorem nonempty_secondEntry_zero_zero (hm : 4 ≤ m) (hn : 3 ≤ n) :
    Nonempty (secondEntry m n R M 0 0 ≃ₗ[R] M) := by
  have hm2 : 2 ≤ m := by omega
  have h₁ := card_pointPicture hm2
  have h₂ := card_copointPicture hm2
  refine (nonempty_secondEntry_equiv_pi (R := R) (M := M) (p := 0) (q := 0) (by omega) hn
    (fun _ : Unit => pointPicture m hm2) (fun _ _ _ => rfl) (fun i => ?_) (fun i hi h => ?_)
    fun i hi h => ?_).map
      fun e => e.trans (LinearEquiv.funUnique Unit R M)
  · refine ⟨fun h => ⟨(), ?_⟩, fun ⟨_, h⟩ => ?_⟩
    · rcases (isCritical_and_reps_iff hm2 hn i).1 ⟨h.1, h.2.2⟩ with h' | h'
      · exact h'.symm
      · have := h.2.1
        rw [h'] at this
        omega
    · obtain ⟨h₃, h₄⟩ := (isCritical_and_reps_iff hm2 hn i).2 (Or.inl h.symm)
      exact ⟨h₃, by rw [← h, h₁], h₄⟩
  · exact i.nonempty.card_pos.ne' h.1
  · have := h.1
    rcases (isCritical_and_reps_iff hm2 hn i).1 ⟨hi, h.2⟩ with h' | h' <;> rw [h'] at this <;> omega

/-- **The row `0`**: `E₂^{m-2,0} ≅ M` for `m ≥ 4`. -/
theorem nonempty_secondEntry_last_zero (hm : 4 ≤ m) (hn : 3 ≤ n) (hp : p + 2 = m) :
    Nonempty (secondEntry m n R M p 0 ≃ₗ[R] M) := by
  have hm2 : 2 ≤ m := by omega
  have h₁ := card_pointPicture hm2
  have h₂ := card_copointPicture hm2
  refine (nonempty_secondEntry_equiv_pi (R := R) (M := M) (p := p) (q := 0) (by omega) hn
    (fun _ : Unit => copointPicture m hm2) (fun _ _ _ => rfl) (fun i => ?_) (fun i hi h => ?_)
    fun i hi h => ?_).map
      fun e => e.trans (LinearEquiv.funUnique Unit R M)
  · refine ⟨fun h => ⟨(), ?_⟩, fun ⟨_, h⟩ => ?_⟩
    · rcases (isCritical_and_reps_iff hm2 hn i).1 ⟨h.1, h.2.2⟩ with h' | h'
      · have := h.2.1
        rw [h'] at this
        omega
      · exact h'.symm
    · obtain ⟨h₃, h₄⟩ := (isCritical_and_reps_iff hm2 hn i).2 (Or.inr h.symm)
      exact ⟨h₃, by rw [← h, h₂]; omega, h₄⟩
  · have := h.1
    rcases (isCritical_and_reps_iff hm2 hn i).1 ⟨hi, h.2⟩ with h' | h' <;> rw [h'] at this <;> omega
  · have := h.1
    rcases (isCritical_and_reps_iff hm2 hn i).1 ⟨hi, h.2⟩ with h' | h' <;> rw [h'] at this <;> omega

/-- **The row `0`**: the other entries are zero. -/
theorem subsingleton_secondEntry_zero (hm : 3 ≤ m) (hn : 3 ≤ n) (h : p ≠ 0) (h' : p + 2 ≠ m) :
    Subsingleton (secondEntry m n R M p 0) := by
  have hm2 : 2 ≤ m := by omega
  have h₁ := card_pointPicture hm2
  have h₂ := card_copointPicture hm2
  refine subsingleton_secondEntry hm hn fun i hi hv => ?_
  have := hv.1
  rcases (isCritical_and_reps_iff hm2 hn i).1 ⟨hi, hv.2⟩ with h' | h' <;> rw [h'] at this <;> omega

end Entries

end TopComb.JoinComplex
