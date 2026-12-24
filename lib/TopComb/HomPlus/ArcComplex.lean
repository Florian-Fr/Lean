module

public import TopComb.HomPlus.ArcPictures
public import TopComb.HomPlus.SupportLevels
public import TopComb.HomPlus.PairSequence

/-!
# The complex of arc pictures

An arc picture is a pair of a proper nonempty set `S` of vertices of the cycle `C_m` and a set of
arcs of `S`, given by the set of their first vertices. The functions on the arc pictures form a
cochain complex, and this complex is the first page of the spectral sequence of `Hom₊(C_m, K_n)`.

* `JoinComplex.ArcPicture m`: the arc pictures.
* `JoinComplex.arcIncidence n j i`, `JoinComplex.arcD m n M`: the incidence numbers `0, 1, -1`, and
  the coboundary on the functions on the arc pictures with values in `M`.
* `JoinComplex.cycleProper m n`: the complex of the cells of `Hom₊(C_m, K_n)` with proper support.
* `JoinComplex.picSum M ω c`: the cochain `∑ σ_V^S(c(S, V))` that belongs to a function `c` on the
  arc pictures.
* `JoinComplex.levelCohomologous_picSum_arcD`: the first differential of the class of `picSum c` is
  the class of `picSum (arcD c)`.
* `JoinComplex.exists_levelCohomologous_picSum`,
  `JoinComplex.eq_zero_of_levelCohomologous_picSum`: the classes of the cochains `picSum c` are the
  elements of the first page, and `c` is determined by the class.
* `JoinComplex.HasArcDegree m n M p q c`: the function `c` vanishes outside the pictures with
  `p + 1` vertices and `t` arcs, where `t (n - 2) = q`.
* `JoinComplex.HasArcDegree.arcD_arcD`: the composition of two coboundaries is zero.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 20.3, pp. 356–357, and
  Subsection 20.6.2, pp. 370–371.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

/-! ### Arc pictures -/

section Pictures

variable {m : ℕ} [NeZero m] {n : ℕ} {M : Type*} [AddCommGroup M] {S V Q : Finset (Fin m)}
  {w : Fin m} {ω : Fin n}

variable (m) in
/-- **Arc pictures**: the pairs `(S, V)` of a proper nonempty set `S` of vertices of the cycle `C_m`
and a set `V` of left ends of `S`. The set `V` stands for the set of the arcs of `S` that begin in
`V`. -/
abbrev ArcPicture : Type :=
  {P : Finset (Fin m) × Finset (Fin m) // P.1.Nonempty ∧ P.1 ≠ univ ∧ P.2 ⊆ leftEnds P.1}

/-- The set of vertices of an arc picture. -/
abbrev ArcPicture.verts (i : ArcPicture m) : Finset (Fin m) := i.1.1

/-- The set of the first vertices of the arcs of an arc picture. -/
abbrev ArcPicture.reps (i : ArcPicture m) : Finset (Fin m) := i.1.2

theorem ArcPicture.nonempty (i : ArcPicture m) : i.verts.Nonempty := i.2.1

theorem ArcPicture.ne_univ (i : ArcPicture m) : i.verts ≠ univ := i.2.2.1

theorem ArcPicture.reps_subset (i : ArcPicture m) : i.reps ⊆ leftEnds i.verts := i.2.2.2

open scoped Classical in
/-- The exponent of the sign in the comparison of `σ_V^S` with the cocycle for the first vertices of
the arcs of `S` that contain the elements of `V`. The choice does not depend on the coefficients. -/
def arcSign (n : ℕ) (S V : Finset (Fin m)) : ℕ :=
  if h : ∃ s : ℕ, ∀ ω : Fin n, ω.val + 1 = n → ∀ (M : Type) [AddCommGroup M] (x : M),
    Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω V x)
      ((-1 : ℤ) ^ s • arcCochain (cyclePlus m (Fin n)) S ω (V.image (arcRoot S)) x)
  then h.choose else 0

/-- The picture `j` arises from the picture `i` by the addition of the vertex `w`: the arcs of `j`
are the arcs that contain an arc of `i`, and no two arcs of `i` lie in one arc of `j`. -/
def IsEnlargement (j i : ArcPicture m) (w : Fin m) : Prop :=
  w ∉ i.verts ∧ insert w i.verts = j.verts ∧ i.reps.image (arcRoot j.verts) = j.reps ∧
    #j.reps = #i.reps

theorem IsEnlargement.eq {j i : ArcPicture m} {w w' : Fin m} (h : IsEnlargement j i w)
    (h' : IsEnlargement j i w') : w = w' := by
  have : w ∈ insert w' i.verts := by
    rw [h'.2.1, ← h.2.1]
    exact mem_insert_self _ _
  exact (mem_insert.1 this).resolve_right h.1

open scoped Classical in
/-- **The incidence number** of two arc pictures. It is `± 1` if `j` arises from `i` by the addition
of a vertex, and `0` otherwise. -/
def arcIncidence (n : ℕ) (j i : ArcPicture m) : ℤ :=
  if h : ∃ w, IsEnlargement j i w then
    (-1) ^ (enlargeExponent n i.verts i.reps h.choose + arcSign n j.verts i.reps) else 0

theorem arcIncidence_eq {j i : ArcPicture m} (h : IsEnlargement j i w) :
    arcIncidence n j i =
      (-1) ^ (enlargeExponent n i.verts i.reps w + arcSign n j.verts i.reps) := by
  have h' : ∃ w, IsEnlargement j i w := ⟨w, h⟩
  rw [arcIncidence, dite_eq_left h', h'.choose_spec.eq h]

theorem arcIncidence_eq_zero {j i : ArcPicture m} (h : ∀ w, ¬ IsEnlargement j i w) :
    arcIncidence n j i = 0 := dite_eq_right fun ⟨w, hw⟩ => h w hw

variable (m n M) in
/-- **The coboundary of the complex of arc pictures.** -/
def arcD : (ArcPicture m → M) →+ (ArcPicture m → M) where
  toFun c j := ∑ i, arcIncidence n j i • c i
  map_zero' := by
    funext j
    simp
  map_add' c c' := by
    funext j
    simp only [Pi.add_apply, smul_add, sum_add_distrib]

theorem arcD_apply (c : ArcPicture m → M) (j : ArcPicture m) :
    arcD m n M c j = ∑ i, arcIncidence n j i • c i := rfl

/-! ### The cochains given by arc pictures -/

variable (m n) in
/-- The complex of the cells of `Hom₊(C_m, K_n)` with proper support. -/
abbrev cycleProper : JoinComplex (Fin m) (Fin n) := (cyclePlus m (Fin n)).properCells

omit [NeZero m] in
theorem mem_cycleProper_iff (hS : S ≠ univ) {η : Fin m → Finset (Fin n)} (h : supp η = S) :
    η ∈ cyclePlus m (Fin n) ↔ η ∈ cycleProper m n := by
  rw [mem_properCells, h, and_iff_left hS]

/-- The cochain `σ_V^S` for an arc picture `(S, V)`. -/
def picCochain (ω : Fin n) (i : ArcPicture m) : M →+ ((Fin m → Finset (Fin n)) → M) :=
  arcCochain (cycleProper m n) i.verts ω i.reps

theorem picCochain_eq (ω : Fin n) (i : ArcPicture m) (x : M) :
    picCochain ω i x = arcCochain (cyclePlus m (Fin n)) i.verts ω i.reps x :=
  (patternCochain_congr_complex (fun _ h => mem_cycleProper_iff i.ne_univ h) x).symm

theorem supported_picCochain (ω : Fin n) (i : ArcPicture m) (x : M) :
    Supported (cycleProper m n) i.verts (picCochain ω i x) := supported_arcCochain _ _

variable (M) in
/-- The cochain `∑ σ_V^S(c(S,V))` for a function `c` on the arc pictures. -/
def picSum (ω : Fin n) : (ArcPicture m → M) →+ ((Fin m → Finset (Fin n)) → M) where
  toFun c := ∑ i, picCochain ω i (c i)
  map_zero' := by simp
  map_add' c c' := by simp only [Pi.add_apply, map_add, sum_add_distrib]

theorem picSum_apply (c : ArcPicture m → M) : picSum M ω c = ∑ i, picCochain ω i (c i) := rfl

/-- The cochains `σ_Q^S`, for sets `Q` of vertices with a neighbour in `S`, are cocycles on the
cells with the support `S`. -/
theorem suppCob_arcCochain_cyclePlus (hm : 2 ≤ m) {Q : Finset (Fin m)}
    (hQ : ∀ v ∈ Q, v - 1 ∈ S ∨ v + 1 ∈ S) (x : M) :
    suppCob (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω Q x) = 0 := by
  funext η
  by_cases h : η ∈ cyclePlus m (Fin n) ∧ supp η = S
  swap
  · exact suppCob_of_not h _
  rw [suppCob_apply h.1 h.2, Pi.zero_apply]
  refine sum_eq_zero fun v _ => ?_
  by_cases hv : v ∈ Q
  · refine sum_eq_zero fun y hy => ?_
    rw [arcCochain, patternCochain_of_not, smul_zero]
    intro hP
    have h' := hP.1 v hv
    rw [eraseAt_self] at h'
    replace h' : (η v).erase y = univ.erase ω := h'
    have hyω : y = ω := by
      by_contra hne
      have : y ∈ univ.erase ω := mem_erase.2 ⟨hne, mem_univ _⟩
      rw [← h'] at this
      exact notMem_erase _ _ this
    refine ne_univ_of_mem_cyclePlus (v := v) hm h.1 h.2 (hQ v hv) ?_
    rw [← insert_erase hy, h', hyω, insert_erase (mem_univ ω)]
  · exact sum_patternCochain_of_notMem x h.1 h.2 hv

/-- The cochains for arc pictures are cocycles on the cells with a fixed support. -/
theorem suppCob_picCochain (hm : 2 ≤ m) (i : ArcPicture m) (x : M) :
    suppCob (cycleProper m n) i.verts (picCochain ω i x) = 0 := by
  rw [← suppCob_congr fun _ h => mem_cycleProper_iff i.ne_univ h, picCochain_eq]
  exact suppCob_arcCochain_cyclePlus hm
    (fun v hv => Or.inr (mem_leftEnds.1 (i.reps_subset hv)).2.2) x

theorem cut_picCochain (i : ArcPicture m) (x : M) (S : Finset (Fin m)) :
    cut (cycleProper m n) S (picCochain ω i x) = if i.verts = S then picCochain ω i x else 0 := by
  split_ifs with h
  · subst h
    exact cut_eq_self (supported_picCochain ω i x)
  · funext η
    by_cases hη : η ∈ cycleProper m n ∧ supp η = S
    · rw [cut_of_mem hη.1 hη.2]
      exact supported_picCochain ω i x η fun h' => h (h'.2.symm.trans hη.2)
    · exact cut_of_not hη _

/-- The coboundary of the cochain of one arc picture. -/
theorem cohomologous_cut_totalCob_picCochain {M : Type} [AddCommGroup M] (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hω : ω.val + 1 = n) (hS : S ≠ univ) (i : ArcPicture m) (x : M) :
    Cohomologous (cycleProper m n) S
      (cut (cycleProper m n) S (totalCob (Fin m) (Fin n) M (picCochain ω i x)))
      (∑ j, cut (cycleProper m n) S (picCochain ω j (arcIncidence n j i • x))) := by
  by_cases h₁ : i.verts = S
  · -- the part with the same support
    subst h₁
    have h₂ : ∑ j, cut (cycleProper m n) i.verts (picCochain ω j (arcIncidence n j i • x)) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rw [cut_picCochain]
      split_ifs with hj
      · rw [arcIncidence_eq_zero, zero_smul, map_zero]
        rintro w ⟨h, h', -⟩
        exact h (by rw [← hj, ← h']; exact mem_insert_self _ _)
      · rfl
    rw [h₂]
    have := suppCob_picCochain (n := n) (ω := ω) hm i x
    rw [suppCob, AddMonoidHom.comp_apply] at this
    rw [this]
    exact .refl _
  by_cases h₂ : ∃ w ∉ i.verts, insert w i.verts = S
  · obtain ⟨w, hw, rfl⟩ := h₂
    have hcob : cut (cycleProper m n) (insert w i.verts)
        (totalCob (Fin m) (Fin n) M (picCochain ω i x)) =
          (-1 : ℤ) ^ enlargeExponent n i.verts i.reps w •
            arcCochain (cycleProper m n) (insert w i.verts) ω i.reps x :=
      cut_totalCob_arcCochain (by omega) hw (i.reps_subset.trans (leftEnds_subset _)) x
    have hc : ∀ (Q : Finset (Fin m)) (y : M),
        arcCochain (cyclePlus m (Fin n)) (insert w i.verts) ω Q y =
          arcCochain (cycleProper m n) (insert w i.verts) ω Q y := fun Q y =>
      patternCochain_congr_complex (fun _ h => mem_cycleProper_iff hS h) y
    obtain ⟨h₃, h₄⟩ := cohomologous_image_arcRoot.{0} hm hn hω hS i.reps_subset
    rw [hcob]
    by_cases hcard : #(i.reps.image (arcRoot (insert w i.verts))) = #i.reps
    · have h₅ : ∃ s : ℕ, ∀ ω : Fin n, ω.val + 1 = n → ∀ (M : Type) [AddCommGroup M] (x : M),
          Cohomologous (cyclePlus m (Fin n)) (insert w i.verts)
            (arcCochain (cyclePlus m (Fin n)) (insert w i.verts) ω i.reps x)
            ((-1 : ℤ) ^ s • arcCochain (cyclePlus m (Fin n)) (insert w i.verts) ω
              (i.reps.image (arcRoot (insert w i.verts))) x) := by
        obtain ⟨s, hs⟩ := h₄ hcard
        refine ⟨s, fun ω' hω' => ?_⟩
        obtain rfl : ω' = ω := Fin.ext (by omega)
        exact hs
      have h₆ := h₅.choose_spec ω hω M x
      have hsign : arcSign n (insert w i.verts) i.reps = h₅.choose := dite_eq_left h₅
      rw [← hsign] at h₆
      have hreps : i.reps.image (arcRoot (insert w i.verts)) ⊆ leftEnds (insert w i.verts) := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
        obtain ⟨hu₁, -, hu₃⟩ := mem_leftEnds.1 (i.reps_subset hu)
        exact arcRoot_mem_leftEnds hS (mem_insert_of_mem hu₁) (Or.inr (mem_insert_of_mem hu₃))
      let j₀ : ArcPicture m := ⟨(insert w i.verts, i.reps.image (arcRoot (insert w i.verts))),
        insert_nonempty _ _, hS, hreps⟩
      have hj₀ : IsEnlargement j₀ i w := ⟨hw, rfl, rfl, hcard⟩
      rw [sum_eq_single j₀, cut_picCochain, ite_eq_left rfl, arcIncidence_eq hj₀, picCochain,
        map_zsmul,
        pow_add, mul_smul]
      · have h₇ := (h₆.congr fun _ h => mem_cycleProper_iff hS h).zsmul
          ((-1 : ℤ) ^ enlargeExponent n i.verts i.reps w)
        rw [hc, hc] at h₇
        exact h₇
      · intro j _ hj
        rw [cut_picCochain]
        split_ifs with hjS
        · rw [arcIncidence_eq_zero, zero_smul, map_zero]
          rintro w' ⟨-, -, h₇, -⟩
          rw [hjS] at h₇
          exact hj (Subtype.ext (Prod.ext hjS h₇.symm))
        · rfl
      · exact fun h => (h (mem_univ _)).elim
    · rw [sum_eq_zero]
      · have h₅ := (((h₃ hcard M x).congr fun _ h => mem_cycleProper_iff hS h).zsmul
          ((-1 : ℤ) ^ enlargeExponent n i.verts i.reps w))
        rwa [smul_zero, hc] at h₅
      · intro j _
        rw [cut_picCochain]
        split_ifs with hjS
        · rw [arcIncidence_eq_zero, zero_smul, map_zero]
          rintro w' ⟨-, -, h₇, h₈⟩
          rw [hjS] at h₇
          exact hcard (by rw [h₇, h₈])
        · rfl
  · -- the other supports
    have h₃ : cut (cycleProper m n) S (totalCob (Fin m) (Fin n) M (picCochain ω i x)) = 0 := by
      funext η
      by_cases hη : η ∈ cycleProper m n ∧ supp η = S
      swap
      · exact cut_of_not hη _
      rw [cut_of_mem hη.1 hη.2, totalCob_apply]
      refine sum_eq_zero fun v _ => sum_eq_zero fun y hy => ?_
      rw [supported_picCochain ω i x _ fun h => ?_, smul_zero]
      have hvS : v ∈ S := hη.2 ▸ mem_supp.2 ⟨y, hy⟩
      have hsub : ∀ u, u ≠ v → (u ∈ i.verts ↔ u ∈ S) := fun u hu => by
        rw [← h.2, ← hη.2, mem_supp, mem_supp, eraseAt_of_ne hu]
      by_cases hv : v ∈ i.verts
      · refine h₁ (Finset.ext fun u => ?_)
        rcases eq_or_ne u v with rfl | hu
        · exact iff_of_true hv hvS
        · exact hsub u hu
      · refine h₂ ⟨v, hv, Finset.ext fun u => ?_⟩
        rcases eq_or_ne u v with rfl | hu
        · exact iff_of_true (mem_insert_self _ _) hvS
        · rw [mem_insert, or_iff_right hu]
          exact hsub u hu
    rw [h₃, sum_eq_zero]
    · exact .refl _
    · intro j _
      rw [cut_picCochain]
      split_ifs with hjS
      · rw [arcIncidence_eq_zero, zero_smul, map_zero]
        rintro w ⟨hw, h', -⟩
        exact h₂ ⟨w, hw, h'.trans hjS⟩
      · rfl

/-- **The coboundary of a sum of the cocycles for arc pictures** is, up to coboundaries of functions
with the same support, given by the coboundary `arcD` of the complex of arc pictures. -/
theorem cohomologous_cut_totalCob_picSum {M : Type} [AddCommGroup M] (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hω : ω.val + 1 = n) (hS : S ≠ univ) (c : ArcPicture m → M) :
    Cohomologous (cycleProper m n) S
      (cut (cycleProper m n) S (totalCob (Fin m) (Fin n) M (picSum M ω c)))
      (cut (cycleProper m n) S (picSum M ω (arcD m n M c))) := by
  have h₁ : cut (cycleProper m n) S (totalCob (Fin m) (Fin n) M (picSum M ω c)) =
      ∑ i, cut (cycleProper m n) S (totalCob (Fin m) (Fin n) M (picCochain ω i (c i))) := by
    rw [picSum_apply, map_sum, map_sum]
  have h₂ : cut (cycleProper m n) S (picSum M ω (arcD m n M c)) =
      ∑ i, ∑ j, cut (cycleProper m n) S (picCochain ω j (arcIncidence n j i • c i)) := by
    rw [picSum_apply, map_sum, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [arcD_apply, map_sum, map_sum]
  rw [h₁, h₂]
  exact .sum fun i _ => cohomologous_cut_totalCob_picCochain hm hn hω hS i (c i)

/-! ### Arc pictures as a basis -/

theorem hasArcBasis_cycleProper (hm : 3 ≤ m) (hn : 3 ≤ n) (hS : S ≠ univ) :
    HasArcBasis M (cycleProper m n) S ω (leftEnds S).powerset :=
  (hasArcBasis_cyclePlus M ω hm (by rwa [Fintype.card_fin]) hS).congr fun _ h =>
    mem_cycleProper_iff hS h

/-- The part of a sum over arc pictures for a set `S` of vertices. -/
theorem cut_picSum (c : ArcPicture m → M) (hS₀ : S.Nonempty) (hS : S ≠ univ) (e : Finset (Fin m) →
    M)
    (he : ∀ i : ArcPicture m, i.verts = S → c i = e i.reps) :
    cut (cycleProper m n) S (picSum M ω c) =
      ∑ Q ∈ (leftEnds S).powerset, arcCochain (cycleProper m n) S ω Q (e Q) := by
  rw [picSum_apply, map_sum]
  simp only [cut_picCochain]
  rw [← sum_filter]
  refine sum_bij (fun i _ => i.reps) ?_ ?_ ?_ ?_
  · intro i hi
    obtain rfl := (mem_filter.1 hi).2
    exact mem_powerset.2 i.reps_subset
  · intro i hi j hj h
    exact Subtype.ext (Prod.ext ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm) h)
  · intro Q hQ
    exact ⟨⟨(S, Q), hS₀, hS, mem_powerset.1 hQ⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩
  · intro i hi
    obtain rfl := (mem_filter.1 hi).2
    rw [he i rfl, picCochain]

/-- Every cocycle on the cells with support `S` is cohomologous to a sum over arc pictures. -/
theorem exists_cohomologous_cut_picSum (hm : 3 ≤ m) (hn : 3 ≤ n) (hS₀ : S.Nonempty) (hS : S ≠ univ)
    (ω : Fin n) {f : (Fin m → Finset (Fin n)) → M} (hf : Supported (cycleProper m n) S f)
    (hd : suppCob (cycleProper m n) S f = 0) :
    ∃ e : Finset (Fin m) → M, ∀ c : ArcPicture m → M,
      (∀ i : ArcPicture m, i.verts = S → c i = e i.reps) →
        Cohomologous (cycleProper m n) S f (cut (cycleProper m n) S (picSum M ω c)) := by
  obtain ⟨e, g, hg, h⟩ := (hasArcBasis_cycleProper (ω := ω) hm hn hS).1 f hf hd
  exact ⟨e, fun c hc => ⟨g, hg, by rw [cut_picSum c hS₀ hS e hc, h]⟩⟩

/-- The coefficients of a sum over arc pictures are determined by the cohomology class. -/
theorem eq_zero_of_cohomologous_cut_picSum (hm : 3 ≤ m) (hn : 3 ≤ n) (c : ArcPicture m → M)
    (h : Cohomologous (cycleProper m n) S (cut (cycleProper m n) S (picSum M ω c)) 0)
    (i : ArcPicture m) (hi : i.verts = S) : c i = 0 := by
  subst hi
  obtain ⟨g, hg, h⟩ := h
  let e : Finset (Fin m) → M := fun Q => if h : Q ⊆ leftEnds i.verts then
    c ⟨(i.verts, Q), i.nonempty, i.ne_univ, h⟩ else 0
  have he : ∀ j : ArcPicture m, j.verts = i.verts → c j = e j.reps := by
    rintro ⟨⟨S', Q⟩, h₁, h₂, h₃⟩ hj
    obtain rfl : S' = i.verts := hj
    exact (dite_eq_left (c := Q ⊆ leftEnds i.verts)
      (t := fun h => c ⟨(i.verts, Q), i.nonempty, i.ne_univ, h⟩) (e := fun _ => 0) h₃).symm
  rw [cut_picSum c i.nonempty i.ne_univ e he, zero_add] at h
  rw [he i rfl]
  exact (hasArcBasis_cycleProper hm hn i.ne_univ).2 e g hg h _ (mem_powerset.2 i.reps_subset)

/-! ### Rows and columns -/

variable (m n M) in
/-- A function on the arc pictures has degree `(p, q)` if it vanishes outside of the pictures with
`p + 1` vertices and `t` arcs, where `t (n - 2) = q`. -/
def HasArcDegree (p q : ℕ) (c : ArcPicture m → M) : Prop :=
  ∀ i : ArcPicture m, ¬ (#i.verts = p + 1 ∧ #i.reps * (n - 2) = q) → c i = 0

variable {p q : ℕ} {c : ArcPicture m → M}

variable (m n M) in
/-- The functions on the arc pictures that vanish outside of the pictures with `k` vertices and `t`
arcs, where `t (n - 2) = q`. For `k = p + 1` these are the functions of degree `(p, q)`. -/
def HasArcSupport (k q : ℕ) (c : ArcPicture m → M) : Prop :=
  ∀ i : ArcPicture m, ¬ (#i.verts = k ∧ #i.reps * (n - 2) = q) → c i = 0

theorem HasArcSupport.eq_zero {c : ArcPicture m → M} (hc : HasArcSupport m n M 0 q c) : c = 0 :=
  funext fun i => hc i fun h => i.nonempty.ne_empty (card_eq_zero.1 h.1)

theorem hasLevel_picCochain (i : ArcPicture m) (x : M) :
    HasLevel (cycleProper m n) #i.verts (picCochain ω i x) := fun η h =>
  supported_picCochain ω i x η fun h' => h ⟨h'.1, by rw [h'.2]⟩

theorem hasLevel_picSum (hc : ∀ i : ArcPicture m, #i.verts ≠ p → c i = 0) :
    HasLevel (cycleProper m n) p (picSum M ω c) := by
  intro η h
  rw [picSum_apply, Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : #i.verts = p
  · exact hasLevel_picCochain i (c i) η (hi ▸ h)
  · rw [hc i hi, map_zero, Pi.zero_apply]

theorem HasArcDegree.hasLevel (hc : HasArcDegree m n M p q c) :
    HasLevel (cycleProper m n) (p + 1) (picSum M ω c) :=
  hasLevel_picSum fun i hi => hc i fun h => hi h.1

/-- The cells on which the cochain of an arc picture is not zero have the size `|S| + |V| (n - 2)`.
-/
theorem size_of_picCochain_ne_zero (hn : 2 ≤ n) (i : ArcPicture m) (x : M)
    {η : Fin m → Finset (Fin n)} (h : picCochain ω i x η ≠ 0) :
    size η = #i.verts + #i.reps * (n - 2) := by
  have h₁ : η ∈ cycleProper m n ∧ supp η = i.verts := by
    by_contra h'
    exact h (supported_picCochain ω i x η h')
  have h₂ : IsPattern i.verts i.reps (fun _ => univ.erase ω) η := by
    by_contra h'
    exact h (patternCochain_of_not x h')
  have hsub : i.reps ⊆ i.verts := i.reps_subset.trans (leftEnds_subset _)
  have h₃ : ∑ v ∈ i.verts \ i.reps, #(η v) = #(i.verts \ i.reps) := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun v hv => h₂.2 v (mem_sdiff.1 hv).1 (mem_sdiff.1 hv).2
  have h₄ : ∑ v ∈ i.reps, #(η v) = #i.reps * (n - 1) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    rw [h₂.1 v hv, card_univ_erase, Fintype.card_fin]
  rw [size_eq_sum_supp, h₁.2, ← sum_sdiff hsub, h₃, h₄, card_sdiff_of_subset hsub]
  have := card_le_card hsub
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
  rw [show l + 2 - 1 = l + 1 by omega, show l + 2 - 2 = l by omega, mul_add]
  omega

theorem HasArcDegree.size_eq (hn : 2 ≤ n) (hc : HasArcDegree m n M p q c)
    {η : Fin m → Finset (Fin n)} (h : size η ≠ p + q + 1) : picSum M ω c η = 0 := by
  rw [picSum_apply, Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : #i.verts = p + 1 ∧ #i.reps * (n - 2) = q
  · by_contra h'
    have := size_of_picCochain_ne_zero hn i _ h'
    omega
  · rw [hc i hi, map_zero, Pi.zero_apply]

/-- The part of a sum over arc pictures for one size. -/
theorem sizePart_picSum (hn : 2 ≤ n) (c : ArcPicture m → M) (k : ℕ) :
    sizePart k (picSum M ω c) =
      picSum M ω fun i => if #i.verts + #i.reps * (n - 2) = k then c i else 0 := by
  rw [picSum_apply, picSum_apply, map_sum]
  refine sum_congr rfl fun i _ => funext fun η => ?_
  by_cases h : picCochain ω i (c i) η = 0
  · have h₁ : sizePart k (picCochain ω i (c i)) η = 0 := by
      by_cases h' : size η = k
      · rw [sizePart_of_eq h', h]
      · exact sizePart_of_ne h' _
    rw [h₁]
    split_ifs
    · exact h.symm
    · rw [map_zero, Pi.zero_apply]
  · have hs := size_of_picCochain_ne_zero hn i _ h
    split_ifs with h'
    · exact sizePart_of_eq (hs.trans h') _
    · rw [map_zero, Pi.zero_apply]
      exact sizePart_of_ne (fun h'' => h' (hs.symm.trans h'')) _

theorem IsEnlargement.card_verts {j i : ArcPicture m} (h : IsEnlargement j i w) :
    #j.verts = #i.verts + 1 := by rw [← h.2.1, card_insert_of_notMem h.1]

/-- The coboundary has degree `(1, 0)`. -/
theorem HasArcDegree.arcD (hc : HasArcDegree m n M p q c) :
    HasArcDegree m n M (p + 1) q (arcD m n M c) := by
  intro j hj
  rw [arcD_apply]
  refine sum_eq_zero fun i _ => ?_
  by_cases h : ∃ w, IsEnlargement j i w
  · obtain ⟨w, hw⟩ := h
    rw [hc i fun h' => hj ⟨by rw [hw.card_verts, h'.1], by rw [hw.2.2.2, h'.2]⟩, smul_zero]
  · rw [arcIncidence_eq_zero (not_exists.1 h), zero_smul]

omit [NeZero m] in
theorem cut_univ_cycleProper (f : (Fin m → Finset (Fin n)) → M) :
    cut (cycleProper m n) univ f = 0 := funext fun _ => cut_of_not (fun h => (mem_properCells.1
        h.1).2 h.2) f

theorem level_picSum_eq_zero (hm : 2 ≤ m) (hc : HasArcDegree m n M p q c) :
    level (p + 1) (cellCob (cycleProper m n) (picSum M ω c)) = 0 := by
  refine (hasLevel_level_cellCob _).ext hasLevel_zero fun S hS => ?_
  rw [level_cut hS, cut_cellCob, map_zero, picSum_apply, map_sum]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i.verts = S
  · subst hi
    exact suppCob_picCochain hm i _
  · funext η
    by_cases hη : η ∈ cycleProper m n ∧ supp η = S
    swap
    · exact suppCob_of_not hη _
    rw [suppCob_apply hη.1 hη.2]
    refine sum_eq_zero fun v _ => sum_eq_zero fun y _ => ?_
    by_cases hi' : #i.verts = p + 1
    · rw [supported_picCochain, smul_zero]
      intro h
      refine hi (eq_of_subset_of_card_le ?_ (by rw [hi', hS]))
      rw [← h.2, ← hη.2]
      exact supp_eraseAt_subset η v y
    · rw [hc i fun h => hi' h.1, map_zero, Pi.zero_apply, smul_zero]

/-- The second part of the coboundary of a sum over arc pictures. -/
theorem levelCohomologous_picSum_arcD {M : Type} [AddCommGroup M] {c : ArcPicture m → M}
    (hm : 2 ≤ m)
    (hn : 3 ≤ n) (hω : ω.val + 1 = n) (hc : HasArcDegree m n M p q c) :
    LevelCohomologous (cycleProper m n) (p + 1 + 1)
      (level (p + 1 + 1) (cellCob (cycleProper m n) (picSum M ω c)))
      (picSum M ω (JoinComplex.arcD m n M c)) := by
  refine (levelCohomologous_iff (hasLevel_level_cellCob _) hc.arcD.hasLevel).2 fun S hS => ?_
  by_cases h : S = univ
  · subst h
    rw [cut_univ_cycleProper, cut_univ_cycleProper]
    exact .refl _
  · rw [level_cut hS, cut_cellCob]
    exact cohomologous_cut_totalCob_picSum hm hn hω h c

/-- The cochains of arc pictures represent all classes of cocycles of level `p + 1`. -/
theorem exists_levelCohomologous_picSum (hm : 3 ≤ m) (hn : 3 ≤ n) (ω : Fin n)
    {f : (Fin m → Finset (Fin n)) → M} (hf : HasLevel (cycleProper m n) (p + 1) f)
    (hs : ∀ η, size η ≠ p + q + 1 → f η = 0)
    (hd : level (p + 1) (cellCob (cycleProper m n) f) = 0) :
    ∃ c : ArcPicture m → M, HasArcDegree m n M p q c ∧
      LevelCohomologous (cycleProper m n) (p + 1) f (picSum M ω c) := by
  have h : ∀ S : Finset (Fin m), #S = p + 1 → S ≠ univ → ∃ e : Finset (Fin m) → M,
      ∀ c : ArcPicture m → M, (∀ i : ArcPicture m, i.verts = S → c i = e i.reps) →
        Cohomologous (cycleProper m n) S (cut (cycleProper m n) S f)
          (cut (cycleProper m n) S (picSum M ω c)) := by
    intro S hS hSu
    refine exists_cohomologous_cut_picSum hm hn (card_pos.1 (by omega)) hSu ω (supported_cut f) ?_
    have h₁ := congrArg (cut (cycleProper m n) S) hd
    rw [level_cut hS, cut_cellCob, map_zero] at h₁
    rw [← h₁]
    funext η
    by_cases hη : η ∈ cycleProper m n ∧ supp η = S
    swap
    · rw [suppCob_of_not hη, suppCob_of_not hη]
    rw [suppCob_apply hη.1 hη.2, suppCob_apply hη.1 hη.2]
    refine sum_congr rfl fun v _ => sum_congr rfl fun y _ => ?_
    have hL := (cycleProper m n).lower (eraseAt_le η v y) hη.1
    by_cases h' : supp (eraseAt η v y) = S
    · rw [cut_of_mem hL h']
    · rw [cut_of_not fun h => h' h.2, hf _ fun h => h' (eq_of_subset_of_card_le
        (hη.2 ▸ supp_eraseAt_subset η v y) (by rw [h.2, hS]))]
  choose e he using h
  let c : ArcPicture m → M := fun i => if hi : #i.verts = p + 1 then
    e i.verts hi i.ne_univ i.reps else 0
  have hc : ∀ i : ArcPicture m, #i.verts ≠ p + 1 → c i = 0 := fun i hi => dite_eq_right hi
  have h₁ : LevelCohomologous (cycleProper m n) (p + 1) f (picSum M ω c) := by
    refine (levelCohomologous_iff hf (hasLevel_picSum hc)).2 fun S hS => ?_
    by_cases hSu : S = univ
    · subst hSu
      rw [cut_univ_cycleProper, cut_univ_cycleProper]
      exact .refl _
    · refine he S hS hSu c fun i hi => ?_
      subst hi
      exact dite_eq_left hS
  obtain ⟨h, hh, h₂⟩ := h₁
  refine ⟨fun i => if #i.verts + #i.reps * (n - 2) = p + q + 1 then c i else 0, fun i hi => ?_,
    sizePart (p + q) h, hh.sizePart _, ?_⟩
  · dsimp only
    split_ifs with h'
    · exact hc i fun h'' => hi ⟨h'', by omega⟩
    · rfl
  · rw [← sizePart_picSum (by omega), ← sizePart_cellCob, ← sizePart_level, ← map_add, ← h₂,
      sizePart_eq_self hs]

/-- The coefficients of a sum over arc pictures are determined by its class. -/
theorem eq_zero_of_levelCohomologous_picSum (hm : 3 ≤ m) (hn : 3 ≤ n) (hc : HasArcDegree m n M p q
    c)
    (h : LevelCohomologous (cycleProper m n) (p + 1) (picSum M ω c) 0) : c = 0 := by
  funext i
  by_cases hi : #i.verts = p + 1
  · have h₁ := (levelCohomologous_iff hc.hasLevel hasLevel_zero).1 h i.verts hi
    rw [map_zero] at h₁
    exact eq_zero_of_cohomologous_cut_picSum hm hn c h₁ i rfl
  · exact hc i fun h => hi h.1

omit [NeZero m] in
/-- The class of the second part of the coboundary depends only on the class of a cocycle. -/
theorem LevelCohomologous.level_cellCob {f g : (Fin m → Finset (Fin n)) → M}
    (h : LevelCohomologous (cycleProper m n) p f g) :
    LevelCohomologous (cycleProper m n) (p + 1) (level (p + 1) (cellCob (cycleProper m n) f))
      (level (p + 1) (cellCob (cycleProper m n) g)) := by
  obtain ⟨k, hk, h⟩ := h
  refine ⟨-level (p + 1) (cellCob (cycleProper m n) k), (hasLevel_level_cellCob k).neg, ?_⟩
  rw [h, map_add, map_add, level_cellCob_level_cellCob hk, map_neg, map_neg]

/-- **The square of the coboundary of the complex of arc pictures is zero.** -/
theorem HasArcDegree.arcD_arcD {M : Type} [AddCommGroup M] {c : ArcPicture m → M} (hm : 3 ≤ m)
    (hn : 3 ≤ n) (hc : HasArcDegree m n M p q c) :
    JoinComplex.arcD m n M (JoinComplex.arcD m n M c) = 0 := by
  let ω : Fin n := ⟨n - 1, by omega⟩
  have hω : ω.val + 1 = n := Nat.sub_add_cancel (by omega)
  refine eq_zero_of_levelCohomologous_picSum (ω := ω) hm hn hc.arcD.arcD ?_
  refine (levelCohomologous_picSum_arcD (by omega) hn hω hc.arcD).symm.trans ?_
  refine (levelCohomologous_picSum_arcD (by omega) hn hω hc).symm.level_cellCob.trans ?_
  have h₁ := cellCob_eq_level_add_level (hc.hasLevel (ω := ω))
  rw [level_picSum_eq_zero (by omega) hc, zero_add] at h₁
  rw [← h₁, cellCob_cellCob, map_zero]
  exact ⟨0, hasLevel_zero, by rw [map_zero, map_zero, add_zero]⟩

end Pictures

end TopComb.JoinComplex
