module

public import TopComb.Arrangement.FaceCounts.SetArrangements
public import TopComb.RealAlg.SignPatterns

/-!
# The number of faces of an arrangement of real hypersurfaces

Let `f i` be `n` real polynomials of degree at most `D ≥ 1` in `d` variables. The faces of the
arrangement of their zero sets are the connected components of the sets on which all `f i` have
prescribed signs. For `n ≥ d` there are at most `(48 e D n / d) ^ d` faces, and at most
`(32 e D n / d) ^ d` of them are cells, which means that no `f i` vanishes on them.

For the proof take a point in each of finitely many faces and a large box that contains the points.
For small numbers `0 < δ < ε` the points lie in different components of the subset of the box where
`|f i|` is different from `δ` and `ε` for all `i`: otherwise two of the points can be connected in
the sets where some `f i` have absolute value at most `δ` and the others have absolute value at
least `ε`, for all `δ > 0`, and by compactness also in the intersection of these sets. For generic
values of the shifts the components are counted in `TopComb.RealAlg.Components`.

## Main results

* `RealAlg.exists_forall_isPreconnected_notMem`: two points that can be connected in all members
  of a decreasing sequence of compact sets can be connected in the intersection.
* `RealAlg.card_le_of_separated`: a bound for the number of points that are separated by shifted
  hypersurfaces.
* `RealAlg.finite_faces_zeroSets`, `RealAlg.ncard_faces_zeroSets_le`: **the number of faces**.
* `RealAlg.ncard_cells_zeroSets_le`: **the number of cells**.

## References

* H. E. Warren, *Lower bounds for approximation by nonlinear manifolds*, Trans. Amer. Math. Soc. 133
  (1968), 167–178.
* R. Pollack, M.-F. Roy, *On the number of cells defined by a set of polynomials*, C. R. Acad. Sci.
  Paris 316 (1993), 573–577.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 6.2.1 and Section 6.2, bibliography and remarks.
-/

@[expose] public section

noncomputable section

open MvPolynomial Set

namespace TopComb.RealAlg

/-! ### Decreasing sequences of compact sets -/

/-- **Connectedness in a decreasing intersection of compact sets.** If the points `x` and `y` lie in
different components of the intersection of a decreasing sequence of compact sets `K n`, then for
some `n` no connected subset of `K n` contains both points. -/
theorem exists_forall_isPreconnected_notMem {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : ℕ → Set X} (hK : Antitone K) (hc : ∀ n, IsCompact (K n)) {x y : X} (hx : ∀ n, x ∈ K n)
    (hy : ∀ n, y ∈ K n) (h : y ∉ connectedComponentIn (⋂ n, K n) x) :
    ∃ n, ∀ C ⊆ K n, IsPreconnected C → x ∈ C → y ∉ C := by
  set L := ⋂ n, K n with hL
  have hxL : x ∈ L := mem_iInter.2 hx
  have hyL : y ∈ L := mem_iInter.2 hy
  have hLc : IsCompact L := (hc 0).of_isClosed_subset (isClosed_iInter fun n => (hc n).isClosed)
    (iInter_subset K 0)
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  -- a set that is open and closed in the intersection and separates the points
  obtain ⟨Z, hZ, hxZ, hyZ⟩ : ∃ Z : Set L, IsClopen Z ∧ (⟨x, hxL⟩ : L) ∈ Z ∧ (⟨y, hyL⟩ : L) ∉ Z := by
    by_contra! h1
    refine h ?_
    rw [connectedComponentIn_eq_image hxL]
    refine ⟨⟨y, hyL⟩, ?_, rfl⟩
    rw [connectedComponent_eq_iInter_isClopen, mem_iInter]
    exact fun Z => h1 Z.1 Z.2.1 Z.2.2
  have h1 : IsCompact (Subtype.val '' Z) := hZ.1.isCompact.image continuous_subtype_val
  have h2 : IsCompact (Subtype.val '' Zᶜ) :=
    hZ.compl.1.isCompact.image continuous_subtype_val
  obtain ⟨U, W, hU, hW, hZU, hZW, hUW⟩ := SeparatedNhds.of_isCompact_isCompact h1 h2 (by
    rw [disjoint_image_iff Subtype.val_injective]
    exact disjoint_compl_right)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact (V := K) (U := U ∪ W) hK.directed_ge
    hc ((hU.union hW).mem_nhdsSet.2 fun z hz => (by
      by_cases hzZ : (⟨z, hz⟩ : L) ∈ Z
      · exact Or.inl (hZU ⟨_, hzZ, rfl⟩)
      · exact Or.inr (hZW ⟨_, hzZ, rfl⟩)))
  refine ⟨n, fun C hCK hC hxC hyC => ?_⟩
  have hxU : x ∈ U := hZU ⟨_, hxZ, rfl⟩
  have hyW : y ∈ W := hZW ⟨_, hyZ, rfl⟩
  obtain ⟨z, -, hzU, hzW⟩ := hC U W hU hW (hCK.trans hn) ⟨x, hxC, hxU⟩ ⟨y, hyC, hyW⟩
  exact disjoint_left.1 hUW hzU hzW

variable {σ ι κ : Type*} [Fintype σ] [Fintype ι] [Fintype κ]

/-! ### Points that are separated by shifted hypersurfaces -/

open scoped Classical in
/-- **A bound for separated points.** Let `g j` be polynomials of degree at most `k ≥ 1` in `d`
variables, let `I j` be nonempty open sets of numbers, and let `P` be a finite set of points in the
box `|x l| < R`. Suppose that for each choice of numbers `δ j` in `I j` the hypersurfaces
`g j = δ j` avoid `P`, and that no connected subset of the box `|x l| ≤ R + 1` that avoids the
hypersurfaces contains two points of `P`. Then `P` has at most as many points as in the bound of
Warren for the polynomials `g j` and the `2 d` facets of a box. -/
theorem card_le_of_separated {k : ℕ} (hk : 1 ≤ k) (g : κ → MvPolynomial σ ℝ)
    (hg : ∀ j, (g j).totalDegree ≤ k) (I : κ → Set ℝ) (hI : ∀ j, IsOpen (I j))
    (hI' : ∀ j, (I j).Nonempty) (P : Finset (σ → ℝ)) {R : ℝ}
    (hR : ∀ x ∈ P, ∀ l, |x l| < R) (hP : ∀ x ∈ P, ∀ j, eval x (g j) ∉ I j)
    (hsep : ∀ δ : κ → ℝ, (∀ j, δ j ∈ I j) → ∀ C : Set (σ → ℝ), IsPreconnected C →
      (∀ x ∈ C, ∀ l, |x l| ≤ R + 1) → (∀ x ∈ C, ∀ j, eval x (g j) ≠ δ j) →
        ∀ x ∈ P, ∀ y ∈ P, x ∈ C → y ∈ C → x = y) :
    P.card ≤ ∑ S ∈ (Finset.univ : Finset (Finset (κ ⊕ σ × Bool))).filter
      (fun S => S.card ≤ Fintype.card σ), 4 ^ S.card * (2 * k) ^ Fintype.card σ := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · -- no variables: at most one point
    refine (Finset.card_le_one.mpr fun x _ y _ => Subsingleton.elim x y).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun S _ => Nat.zero_le _)
      (show (∅ : Finset (κ ⊕ σ × Bool)) ∈ _ by simp))
    simp
  -- the open set of admissible parameters
  set J : (κ ⊕ σ × Bool) ⊕ σ → Set ℝ := fun q => match q with
    | .inl (.inl j) => I j
    | .inl (.inr (_, true)) => Ioo R (R + 1)
    | .inl (.inr (_, false)) => Ioo (-R - 1) (-R)
    | .inr _ => univ
  have hJopen : ∀ q, IsOpen (J q) := by
    rintro ((j | ⟨_, _ | _⟩) | _) <;> simp [J, isOpen_Ioo, hI]
  have hJne : ∀ q, (J q).Nonempty := by
    rintro ((j | ⟨_, _ | _⟩) | _) <;> simp [J, hI']
  obtain ⟨p, hpO, hgen⟩ := exists_generic (boxFamily g)
    (isOpen_set_pi finite_univ fun q _ => hJopen q) (univ_pi_nonempty_iff.mpr hJne)
  have hpJ : ∀ q, p q ∈ J q := fun q => hpO q (mem_univ q)
  set δ : κ ⊕ σ × Bool → ℝ := fun j => p (.inl j)
  have hδg : ∀ j, δ (.inl j) ∈ I j := fun j => hpJ (.inl (.inl j))
  have hδt : ∀ l, R < δ (.inr (l, true)) ∧ δ (.inr (l, true)) < R + 1 :=
    fun l => hpJ (.inl (.inr (l, true)))
  have hδf : ∀ l, -R - 1 < δ (.inr (l, false)) ∧ δ (.inr (l, false)) < -R :=
    fun l => hpJ (.inl (.inr (l, false)))
  have hdeg : ∀ j, (boxFamily g j).totalDegree ≤ k := by
    rintro (j | ⟨l, b⟩)
    · exact hg j
    · simpa [boxFamily, totalDegree_X] using hk
  have hevX : ∀ x l b, eval x (boxFamily g (.inr (l, b))) = x l := by simp [boxFamily]
  have hPW : ∀ x ∈ P, x ∈ complementSet (boxFamily g) δ := by
    rintro x hx (j | ⟨l, b⟩)
    · exact fun h => hP x hx j (by
        change eval x (g j) = _ at h
        rw [h]
        exact hδg j)
    · rw [hevX]
      have := abs_lt.mp (hR x hx l)
      cases b
      · have := (hδf l).2
        intro h
        linarith
      · have := (hδt l).1
        intro h
        linarith
  -- the components of the points lie in the box
  have hbox : ∀ x ∈ P, ∀ y ∈ connectedComponentIn (complementSet (boxFamily g) δ) x, ∀ l,
      δ (.inr (l, false)) ≤ y l ∧ y l ≤ δ (.inr (l, true)) := by
    intro x hx y hy l
    have hxl := abs_lt.mp (hR x hx l)
    have h1 := mul_pos_of_mem_component hy (.inr (l, true))
    have h2 := mul_pos_of_mem_component hy (.inr (l, false))
    rw [hevX, hevX] at h1 h2
    have ht := (hδt l).1
    have hf' := (hδf l).2
    constructor
    · by_contra! hlt
      nlinarith
    · by_contra! hlt
      nlinarith
  have hcard := card_le_of_generic hk hdeg hgen P hPW (fun x hx y hy hxy => ?_) fun x hx => ?_
  · convert hcard
  · refine hsep (fun j => δ (.inl j)) hδg _ isPreconnected_connectedComponentIn (fun z hz l => ?_)
      (fun z hz j => (connectedComponentIn_subset _ _ hz : z ∈ complementSet _ _) (.inl j))
      x hx y hy
      (mem_connectedComponentIn (hPW x hx)) hxy
    have h1 := hbox x hx z hz l
    exact abs_le.2 ⟨by linarith [(hδf l).1], by linarith [(hδt l).2]⟩
  · set B : Set (σ → ℝ) := univ.pi fun l => Icc (δ (.inr (l, false))) (δ (.inr (l, true)))
    have hB : IsCompact B := isCompact_univ_pi fun l => isCompact_Icc
    exact hB.of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy l _ => hbox x hx y hy l) hB.isClosed)

/-- A box that contains a given finite set of points. -/
private theorem exists_box (P : Finset (σ → ℝ)) : ∃ R : ℝ, ∀ x ∈ P, ∀ l, |x l| < R := by
  refine ⟨1 + ∑ x ∈ P, ∑ l, |x l|, fun x hx l => ?_⟩
  have h1 : |x l| ≤ ∑ l', |x l'| :=
    Finset.single_le_sum (f := fun l' => |x l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  have h2 : ∑ l', |x l'| ≤ ∑ x' ∈ P, ∑ l', |x' l'| :=
    Finset.single_le_sum (f := fun x' : σ → ℝ => ∑ l', |x' l'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx
  linarith

omit [Fintype σ] in
/-- A lower bound for the absolute values of the polynomials at the points where they do not
vanish. -/
private theorem exists_gap (f : ι → MvPolynomial σ ℝ) (P : Finset (σ → ℝ)) :
    ∃ η > 0, ∀ x ∈ P, ∀ i, eval x (f i) ≠ 0 → η ≤ |eval x (f i)| := by
  classical
  obtain ⟨η, hη, h⟩ := exists_pos_le_of_finset
    (s := ((P ×ˢ Finset.univ).filter fun q : (σ → ℝ) × ι => eval q.1 (f q.2) ≠ 0).image
      fun q => |eval q.1 (f q.2)|) (by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
      exact abs_pos.mpr (Finset.mem_filter.mp hq).2)
  exact ⟨η, hη, fun x hx i h0 => h _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, h0⟩, rfl⟩)⟩

omit [Fintype σ] in
/-- On a connected set that avoids the level `δ` a polynomial that is larger than `δ` at one point
is larger than `δ` at all points. -/
private theorem lt_of_isPreconnected {C : Set (σ → ℝ)} (hC : IsPreconnected C)
    {q : MvPolynomial σ ℝ} {δ : ℝ} (h : ∀ z ∈ C, eval z q ≠ δ) {x y : σ → ℝ}
    (hx : x ∈ C) (hy : y ∈ C) (hxδ : δ < eval x q) : δ < eval y q := by
  by_contra! h1
  obtain ⟨z, hz, hzδ⟩ := hC.intermediate_value hy hx
    (continuous_eval q).continuousOn ⟨h1, hxδ.le⟩
  exact h z hz hzδ

omit [Fintype σ] in
private theorem gt_of_isPreconnected {C : Set (σ → ℝ)} (hC : IsPreconnected C)
    {q : MvPolynomial σ ℝ} {δ : ℝ} (h : ∀ z ∈ C, eval z q ≠ δ) {x y : σ → ℝ}
    (hx : x ∈ C) (hy : y ∈ C) (hxδ : eval x q < δ) : eval y q < δ := by
  by_contra! h1
  obtain ⟨z, hz, hzδ⟩ := hC.intermediate_value hx hy
    (continuous_eval q).continuousOn ⟨hxδ.le, h1⟩
  exact h z hz hzδ

/-! ### The number of faces -/

/-- The zero sets of the polynomials `f i`. -/
abbrev zeroSets (f : ι → MvPolynomial σ ℝ) : ι → Set (σ → ℝ) := fun i => {x | eval x (f i) = 0}

omit [Fintype σ] [Fintype ι] in
theorem face_zeroSets_eq (f : ι → MvPolynomial σ ℝ) (x : σ → ℝ) :
    SetArrangement.face (zeroSets f) x = connectedComponentIn
      {y | ∀ i, SignType.sign (eval y (f i)) = SignType.sign (eval x (f i))} x :=
  SetArrangement.face_zeroSets (p := fun i x => eval x (f i)) (fun i => continuous_eval (f i)) x

omit [Fintype ι] in
/-- For points `P` in different faces there is a number `δ > 0` such that no two of them can be
connected in the part of a box where the polynomials that vanish at the first point have absolute
value at most `δ` and the others have absolute value at least `ε`. -/
private theorem exists_separating (f : ι → MvPolynomial σ ℝ) (P : Finset (σ → ℝ)) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hP : ∀ x ∈ P, ∀ y ∈ P, y ∈ SetArrangement.face (zeroSets f) x → x = y) :
    ∃ δ > 0, δ < ε ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ C : Set (σ → ℝ), IsPreconnected C → x ∈ C → y ∈ C →
      (∀ z ∈ C, ∀ l, |z l| ≤ R + 1) →
      (∀ z ∈ C, ∀ i, (eval x (f i) = 0 → |eval z (f i)| ≤ δ) ∧
        (0 < eval x (f i) → ε ≤ eval z (f i)) ∧ (eval x (f i) < 0 → eval z (f i) ≤ -ε)) →
      x = y := by
  classical
  -- one pair of points
  have key : ∀ x ∈ P, ∀ y ∈ P, ∃ δ > 0, ∀ C : Set (σ → ℝ), IsPreconnected C → x ∈ C → y ∈ C →
      (∀ z ∈ C, ∀ l, |z l| ≤ R + 1) →
      (∀ z ∈ C, ∀ i, (eval x (f i) = 0 → |eval z (f i)| ≤ δ) ∧
        (0 < eval x (f i) → ε ≤ eval z (f i)) ∧ (eval x (f i) < 0 → eval z (f i) ≤ -ε)) →
      x = y := by
    intro x hx y hy
    let K : ℕ → Set (σ → ℝ) := fun n => {z | (∀ l, z l ∈ Icc (-(R + 1)) (R + 1)) ∧ ∀ i,
      (eval x (f i) = 0 → |eval z (f i)| ≤ 1 / ((n : ℝ) + 1)) ∧
        (0 < eval x (f i) → ε ≤ eval z (f i)) ∧ (eval x (f i) < 0 → eval z (f i) ≤ -ε)}
    have hanti : Antitone K := fun m n hmn z hz => ⟨hz.1, fun i => ⟨fun h =>
      ((hz.2 i).1 h).trans (Nat.one_div_le_one_div hmn), (hz.2 i).2⟩⟩
    have hcomp : ∀ n, IsCompact (K n) := fun n => by
      have hB : IsCompact {z : σ → ℝ | ∀ l, z l ∈ Icc (-(R + 1)) (R + 1)} := by
        have := isCompact_univ_pi fun _ : σ => isCompact_Icc (a := -(R + 1)) (b := R + 1)
        simpa [Set.pi] using this
      have hcl : IsClosed {z : σ → ℝ | ∀ i,
          (eval x (f i) = 0 → |eval z (f i)| ≤ 1 / ((n : ℝ) + 1)) ∧
          (0 < eval x (f i) → ε ≤ eval z (f i)) ∧ (eval x (f i) < 0 → eval z (f i) ≤ -ε)} := by
        have hc : ∀ i, Continuous fun z : σ → ℝ => eval z (f i) := fun i => continuous_eval (f i)
        simp only [ofPred_forall, ofPred_and]
        refine isClosed_iInter fun i => ?_
        exact (isClosed_iInter fun _ => isClosed_le (hc i).abs continuous_const).inter
          ((isClosed_iInter fun _ => isClosed_le continuous_const (hc i)).inter
            (isClosed_iInter fun _ => isClosed_le (hc i) continuous_const))
      exact hB.inter_right hcl
    by_cases h0 : ∀ n, x ∈ K n ∧ y ∈ K n
    · by_cases hxy : x = y
      · exact ⟨1, one_pos, fun _ _ _ _ _ _ => hxy⟩
      · obtain ⟨n, hn⟩ := exists_forall_isPreconnected_notMem hanti hcomp (fun n => (h0 n).1)
          (fun n => (h0 n).2) (fun h => hxy (hP x hx y hy (by
            rw [face_zeroSets_eq]
            refine connectedComponentIn_mono x (fun z hz => mem_ofPred_eq ▸ fun i => ?_) h
            rw [mem_iInter] at hz
            rcases lt_trichotomy (eval x (f i)) 0 with h1 | h1 | h1
            · rw [sign_neg h1, sign_neg (by linarith [((hz 0).2 i).2.2 h1])]
            · have h2 : |eval z (f i)| ≤ 0 := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
                fun n => ((hz n).2 i).1 h1
              rw [h1, abs_nonpos_iff.1 h2]
            · rw [sign_pos h1, sign_pos (by linarith [((hz 0).2 i).2.1 h1])])))
        refine ⟨1 / ((n : ℝ) + 1), by positivity, fun C hC hxC hyC hb hC' => ?_⟩
        exact absurd hyC (hn C (fun z hz => ⟨fun l => abs_le.1 (hb z hz l), hC' z hz⟩) hC hxC)
    · push Not at h0
      obtain ⟨n, hn⟩ := h0
      refine ⟨1 / ((n : ℝ) + 1), by positivity, fun C hC hxC hyC hb hC' => ?_⟩
      exact absurd ⟨fun l => abs_le.1 (hb y hyC l), hC' y hyC⟩
        (hn ⟨fun l => abs_le.1 (hb x hxC l), hC' x hxC⟩)
  choose! δ hδ hδP using key
  obtain ⟨δ₀, h0, h1⟩ := exists_pos_le_of_finset
    (s := insert (ε / 2) ((P ×ˢ P).image fun q => δ q.1 q.2)) (by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact half_pos hε
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
        exact hδ _ (Finset.mem_product.1 hq).1 _ (Finset.mem_product.1 hq).2)
  refine ⟨δ₀, h0, (h1 _ (Finset.mem_insert_self _ _)).trans_lt (half_lt_self hε),
    fun x hx y hy C hC hxC hyC hb hC' => hδP x hx y hy C hC hxC hyC hb fun z hz i =>
      ⟨fun h => ((hC' z hz i).1 h).trans (h1 _ (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩))), (hC' z hz i).2⟩⟩

open scoped Classical in
/-- **Points in different faces** of the arrangement of the zero sets of `n` polynomials of degree
at most `D ≥ 1` in `d` variables: the bound of Warren for `4 n + 2 d` polynomials. -/
theorem card_le_of_faces {D : ℕ} (hD : 1 ≤ D) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ D) (P : Finset (σ → ℝ))
    (hP : ∀ x ∈ P, ∀ y ∈ P, y ∈ SetArrangement.face (zeroSets f) x → x = y) :
    P.card ≤ ∑ S ∈ (Finset.univ : Finset (Finset ((ι × Bool × Bool) ⊕ σ × Bool))).filter
      (fun S => S.card ≤ Fintype.card σ), 4 ^ S.card * (2 * D) ^ Fintype.card σ := by
  obtain ⟨R, hR⟩ := exists_box P
  obtain ⟨η, hη, hgap⟩ := exists_gap f P
  obtain ⟨δ, hδ, hδη, hsep⟩ := exists_separating f P R (half_pos hη) hP
  -- the levels: `(i, b, s)` stands for a small level (`b`) or a large one, with the sign `s`
  let I : ι × Bool × Bool → Set ℝ := fun q => match q with
    | (_, true, true) => Ioo 0 δ
    | (_, true, false) => Ioo (-δ) 0
    | (_, false, true) => Ioo (η / 2) η
    | (_, false, false) => Ioo (-η) (-(η / 2))
  refine card_le_of_separated hD (fun q : ι × Bool × Bool => f q.1) (fun q => hf q.1) I ?_ ?_ P hR
    ?_ ?_
  · rintro ⟨i, _ | _, _ | _⟩ <;> exact isOpen_Ioo
  · rintro ⟨i, _ | _, _ | _⟩ <;> refine nonempty_Ioo.2 ?_ <;> linarith
  · rintro x hx ⟨i, b, s⟩ h
    have h1 : eval x (f i) ≠ 0 ∧ |eval x (f i)| < η := by
      rcases b with _ | _ <;> rcases s with _ | _ <;> obtain ⟨h1, h2⟩ := h
      · exact ⟨by linarith, abs_lt.2 ⟨h1, by linarith⟩⟩
      · exact ⟨by linarith, abs_lt.2 ⟨by linarith, h2⟩⟩
      · exact ⟨h2.ne, abs_lt.2 ⟨by linarith, by linarith⟩⟩
      · exact ⟨h1.ne', abs_lt.2 ⟨by linarith, by linarith⟩⟩
    exact absurd (hgap x hx i h1.1) (not_le.2 h1.2)
  · intro a ha C hC hb hCa x hx y hy hxC hyC
    refine hsep x hx y hy C hC hxC hyC hb fun z hz i => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h1 : 0 < a (i, true, true) ∧ a (i, true, true) < δ := ha (i, true, true)
      have h2 : -δ < a (i, true, false) ∧ a (i, true, false) < 0 := ha (i, true, false)
      have h3 := gt_of_isPreconnected hC (fun z hz => hCa z hz (i, true, true)) hxC hz
        (by rw [h]; exact h1.1)
      have h4 := lt_of_isPreconnected hC (fun z hz => hCa z hz (i, true, false)) hxC hz
        (by rw [h]; exact h2.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have h1 : η / 2 < a (i, false, true) ∧ a (i, false, true) < η := ha (i, false, true)
      have h2 := hgap x hx i h.ne'
      rw [abs_of_pos h] at h2
      have h3 := lt_of_isPreconnected hC (fun z hz => hCa z hz (i, false, true)) hxC hz
        (h1.2.trans_le h2)
      linarith
    · have h1 : -η < a (i, false, false) ∧ a (i, false, false) < -(η / 2) := ha (i, false, false)
      have h2 := hgap x hx i h.ne
      rw [abs_of_neg h] at h2
      have h3 := gt_of_isPreconnected hC (fun z hz => hCa z hz (i, false, false)) hxC hz
        (by linarith)
      linarith

open scoped Classical in
/-- **Points in different cells** of the arrangement of the zero sets of `n` polynomials of degree
at most `D ≥ 1` in `d` variables: the bound of Warren for `2 n + 2 d` polynomials. -/
theorem card_le_of_cells {D : ℕ} (hD : 1 ≤ D) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ D) (P : Finset (σ → ℝ)) (h0 : ∀ x ∈ P, ∀ i, eval x (f i) ≠ 0)
    (hP : ∀ x ∈ P, ∀ y ∈ P, y ∈ SetArrangement.face (zeroSets f) x → x = y) :
    P.card ≤ ∑ S ∈ (Finset.univ : Finset (Finset ((ι × Bool) ⊕ σ × Bool))).filter
      (fun S => S.card ≤ Fintype.card σ), 4 ^ S.card * (2 * D) ^ Fintype.card σ := by
  obtain ⟨R, hR⟩ := exists_box P
  obtain ⟨η, hη, hgap⟩ := exists_gap f P
  let I : ι × Bool → Set ℝ := fun q => match q with
    | (_, true) => Ioo 0 η
    | (_, false) => Ioo (-η) 0
  refine card_le_of_separated hD (fun q : ι × Bool => f q.1) (fun q => hf q.1) I ?_ ?_ P hR
    ?_ ?_
  · rintro ⟨i, _ | _⟩ <;> exact isOpen_Ioo
  · rintro ⟨i, _ | _⟩ <;> refine nonempty_Ioo.2 ?_ <;> linarith
  · rintro x hx ⟨i, s⟩ h
    have h1 : |eval x (f i)| < η := by
      rcases s with _ | _ <;> obtain ⟨h1, h2⟩ := h <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
    exact absurd (hgap x hx i (h0 x hx i)) (not_le.2 h1)
  · intro a ha C hC _ hCa x hx y hy hxC hyC
    refine hP x hx y hy ?_
    rw [face_zeroSets_eq]
    refine hC.subset_connectedComponentIn hxC (fun z hz => mem_ofPred_eq ▸ fun i => ?_) hyC
    have h2 := hgap x hx i (h0 x hx i)
    rcases lt_or_gt_of_ne (h0 x hx i) with h | h
    · have h1 : -η < a (i, false) ∧ a (i, false) < 0 := ha (i, false)
      rw [abs_of_neg h] at h2
      have h3 := gt_of_isPreconnected hC (fun z hz => hCa z hz (i, false)) hxC hz (by linarith)
      rw [sign_neg h, sign_neg (h3.trans h1.2)]
    · have h1 : 0 < a (i, true) ∧ a (i, true) < η := ha (i, true)
      rw [abs_of_pos h] at h2
      have h3 := lt_of_isPreconnected hC (fun z hz => hCa z hz (i, true)) hxC hz (by linarith)
      rw [sign_pos h, sign_pos (h1.1.trans h3)]

omit [Fintype ι] in
/-- A bound for the finite sets of representatives of a set of faces bounds the set. -/
private theorem finite_and_ncard_le (f : ι → MvPolynomial σ ℝ) (T : Set (σ → ℝ)) (N : ℕ)
    (h : ∀ P : Finset (σ → ℝ), ↑P ⊆ T →
      (∀ x ∈ P, ∀ y ∈ P, y ∈ SetArrangement.face (zeroSets f) x → x = y) → P.card ≤ N) :
    (SetArrangement.face (zeroSets f) '' T).Finite ∧
      (SetArrangement.face (zeroSets f) '' T).ncard ≤ N := by
  classical
  have key : ∀ Q : Finset (Set (σ → ℝ)), ↑Q ⊆ SetArrangement.face (zeroSets f) '' T →
      Q.card ≤ N := by
    intro Q hQ
    choose! x hx hxQ using fun F (hF : F ∈ Q) => hQ hF
    rw [← Finset.card_image_of_injOn (f := x) (s := Q) fun F hF G hG hFG => by
      rw [← hxQ F hF, ← hxQ G hG, hFG]]
    refine h _ (fun y hy => ?_) fun y hy z hz hyz => ?_
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact hx F hF
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hz
      have h1 := SetArrangement.face_eq hyz
      rw [hxQ F hF, hxQ G hG] at h1
      rw [h1]
  have hfin : (SetArrangement.face (zeroSets f) '' T).Finite := by
    by_contra hinf
    obtain ⟨Q, hQ, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have := key Q hQ
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact key _ (by simp)

/-- **An arrangement of real hypersurfaces has finitely many faces.** -/
theorem finite_faces_zeroSets (f : ι → MvPolynomial σ ℝ) :
    (SetArrangement.faces (zeroSets f)).Finite := by
  classical
  rw [SetArrangement.faces, ← image_univ]
  exact (finite_and_ncard_le f univ _ fun P _ hP => card_le_of_faces
    (D := 1 + ∑ i, (f i).totalDegree) (by omega) f (fun i =>
      (Finset.single_le_sum (f := fun i => (f i).totalDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans (by omega)) P hP).1

/-- The number of faces for an arbitrary number `n` of polynomials: the bound
`(48 e D max(n, d) / d) ^ d`. -/
theorem ncard_faces_zeroSets_le_max {D : ℕ} (hD : 1 ≤ D) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ D) :
    ((SetArrangement.faces (zeroSets f)).ncard : ℝ) ≤
      (48 * Real.exp 1 * D * max (Fintype.card ι) (Fintype.card σ) / Fintype.card σ) ^
        Fintype.card σ := by
  classical
  have hle := (finite_and_ncard_le f univ _ fun P _ hP => card_le_of_faces hD f hf P hP).2
  rw [image_univ] at hle
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with hd | hd
  · -- no variables: there is one point
    have hσ : IsEmpty σ := Fintype.card_eq_zero_iff.mp hd
    have h1 : (SetArrangement.faces (zeroSets f)).ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.2 (by
        rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩
        rw [Subsingleton.elim y z])
    rw [hd, pow_zero]
    exact_mod_cast h1
  have hκ : Fintype.card ((ι × Bool × Bool) ⊕ σ × Bool) =
      4 * Fintype.card ι + 2 * Fintype.card σ := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  refine ((Nat.cast_le.2 hle).trans (sum_four_pow_mul_le ((ι × Bool × Bool) ⊕ σ × Bool) hd
    (by omega) D)).trans ?_
  have hd' : (0 : ℝ) < Fintype.card σ := by exact_mod_cast hd
  refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ hd'.le) _
  rw [hκ]
  push_cast
  calc 8 * Real.exp 1 * D * (4 * Fintype.card ι + 2 * Fintype.card σ)
      ≤ 8 * Real.exp 1 * D * (4 * max (Fintype.card ι : ℝ) (Fintype.card σ) +
        2 * max (Fintype.card ι : ℝ) (Fintype.card σ)) := by
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]
    _ = 48 * Real.exp 1 * D * max (Fintype.card ι : ℝ) (Fintype.card σ) := by ring

/-- **The number of faces of an arrangement of real hypersurfaces** (H. E. Warren, 1968; R. Pollack
and M.-F. Roy, 1993): the zero sets of `n ≥ d` polynomials of degree at most `D ≥ 1` in `d`
variables have an arrangement with at most `(48 e D n / d) ^ d` faces. -/
theorem ncard_faces_zeroSets_le {D : ℕ} (hD : 1 ≤ D) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ D) (hn : Fintype.card σ ≤ Fintype.card ι) :
    ((SetArrangement.faces (zeroSets f)).ncard : ℝ) ≤
      (48 * Real.exp 1 * D * Fintype.card ι / Fintype.card σ) ^ Fintype.card σ := by
  have h := ncard_faces_zeroSets_le_max hD f hf
  rwa [max_eq_left (by exact_mod_cast hn)] at h

/-- For `n ≥ 1` polynomials the number of faces is at most `(48 e D n) ^ d`. -/
theorem ncard_faces_zeroSets_le_pow [Nonempty ι] {D : ℕ} (hD : 1 ≤ D) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ D) :
    ((SetArrangement.faces (zeroSets f)).ncard : ℝ) ≤
      (48 * Real.exp 1 * D * Fintype.card ι) ^ Fintype.card σ := by
  refine (ncard_faces_zeroSets_le_max hD f hf).trans ?_
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with hd | hd
  · simp [hd]
  have hd' : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hd
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_le_iff₀ (by linarith), mul_assoc _ (Fintype.card ι : ℝ), Nat.cast_max]
  exact mul_le_mul_of_nonneg_left (max_le (le_mul_of_one_le_right (by linarith) hd')
    (le_mul_of_one_le_left (by linarith) hn)) (by positivity)

/-- **The number of cells** (H. E. Warren, 1968): the zero sets of `n ≥ d` polynomials of degree at
most `D ≥ 1` in `d` variables have an arrangement with at most `(32 e D n / d) ^ d` cells, the faces
on which no polynomial vanishes. -/
theorem ncard_cells_zeroSets_le {D : ℕ} (hD : 1 ≤ D) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ D) (hn : Fintype.card σ ≤ Fintype.card ι) :
    ((SetArrangement.face (zeroSets f) '' {x | ∀ i, eval x (f i) ≠ 0}).ncard : ℝ) ≤
      (32 * Real.exp 1 * D * Fintype.card ι / Fintype.card σ) ^ Fintype.card σ := by
  classical
  have hle := (finite_and_ncard_le f {x | ∀ i, eval x (f i) ≠ 0} _ fun P hP0 hP =>
    card_le_of_cells hD f hf P (fun x hx => hP0 hx) hP).2
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with hd | hd
  · have hσ : IsEmpty σ := Fintype.card_eq_zero_iff.mp hd
    have h1 : (SetArrangement.face (zeroSets f) '' {x | ∀ i, eval x (f i) ≠ 0}).ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.2 (by
        rintro _ ⟨y, -, rfl⟩ _ ⟨z, -, rfl⟩
        rw [Subsingleton.elim y z])
    rw [hd, pow_zero]
    exact_mod_cast h1
  have hκ : Fintype.card ((ι × Bool) ⊕ σ × Bool) = 2 * Fintype.card ι + 2 * Fintype.card σ := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  refine ((Nat.cast_le.2 hle).trans (sum_four_pow_mul_le ((ι × Bool) ⊕ σ × Bool) hd
    (by omega) D)).trans ?_
  have hn' : (Fintype.card σ : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hd' : (0 : ℝ) < Fintype.card σ := by exact_mod_cast hd
  refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ hd'.le) _
  rw [hκ]
  push_cast
  calc 8 * Real.exp 1 * D * (2 * Fintype.card ι + 2 * Fintype.card σ)
      ≤ 8 * Real.exp 1 * D * (2 * Fintype.card ι + 2 * Fintype.card ι) := by gcongr
    _ = 32 * Real.exp 1 * D * Fintype.card ι := by ring

end TopComb.RealAlg
