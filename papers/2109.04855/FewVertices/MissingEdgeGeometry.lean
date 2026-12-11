module

public import FewVertices.Defs
public import TopComb.Tverberg.JoinPower

@[expose] public section

/-! # Deleting the endpoints of a missing edge and restoring them at opposite heights -/

noncomputable section
namespace FewVertices.MissingEdge

open TopComb

variable {N D : ℕ}

/-- The surviving vertices after first removing `v`, then vertex `b` in the remaining list. -/
def baseIndex (v : Fin (N+3)) (b : Fin (N+2)) : Fin (N+1) ↪ Fin (N+3) :=
  b.succAboveEmb.trans v.succAboveEmb

/-- Restore two assigned values to a tuple on the surviving vertices. -/
def insertTwo {A : Type*} (v : Fin (N+3)) (b : Fin (N+2))
    (a c : A) (x : Fin (N+1) → A) : Fin (N+3) → A :=
  v.insertNth (α := fun _ => A) a (b.insertNth (α := fun _ => A) c x)

private theorem sum_split {A : Type*} [AddCommMonoid A] (v : Fin (N+3)) (b : Fin (N+2))
    (f : Fin (N+3) → A) :
    ∑ i, f i = f v + (f (v.succAbove b) + ∑ i, f (baseIndex v b i)) := by
  rw [Fin.sum_univ_succAbove _ v, Fin.sum_univ_succAbove _ b]
  rfl

/-- The full subcomplex on the surviving vertices, reindexed as a smaller standard simplex. -/
def deletion (K : Cx (N+2)) (v : Fin (N+3)) (b : Fin (N+2)) : Cx N where
  faces := {s | s.map (baseIndex v b) ∈ K.faces}
  nonempty_of_mem _ hs := Finset.map_nonempty.mp (K.nonempty_of_mem _ hs)
  down_closed _ hs _ hts ht := K.down_closed _ hs _ (Finset.map_subset_map.mpr hts) ht.map

/-- Extend surviving barycentric coordinates by zero at both deleted vertices. -/
def pad (v : Fin (N+3)) (b : Fin (N+2)) : (Fin (N+1) → ℝ) → Fin (N+3) → ℝ :=
  insertTwo v b 0 0

@[simp] theorem pad_apex (v : Fin (N+3)) (b : Fin (N+2)) (x : Fin (N+1) → ℝ) :
    pad v b x v = 0 := by simp [pad, insertTwo]

@[simp] theorem pad_second (v : Fin (N+3)) (b : Fin (N+2)) (x : Fin (N+1) → ℝ) :
    pad v b x (v.succAbove b) = 0 := by simp [pad, insertTwo]

@[simp] theorem pad_base (v : Fin (N+3)) (b : Fin (N+2)) (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    pad v b x (baseIndex v b i) = x i := by simp [pad, insertTwo, baseIndex]

theorem continuous_pad (v : Fin (N+3)) (b : Fin (N+2)) : Continuous (pad v b) := by
  apply continuous_pi
  refine (Fin.forall_iff_succAbove v).2 ⟨?_, (Fin.forall_iff_succAbove b).2 ⟨?_, ?_⟩⟩
  · simpa only [pad_apex] using (continuous_const : Continuous (fun _ : Fin (N+1) → ℝ => (0 : ℝ)))
  · simpa only [pad_second] using (continuous_const : Continuous (fun _ : Fin (N+1) → ℝ => (0 : ℝ)))
  · intro i
    change Continuous (fun x => pad v b x (baseIndex v b i))
    simpa only [pad_base] using continuous_apply (A := fun _ : Fin (N+1) => ℝ) i

theorem pad_injective (v : Fin (N+3)) (b : Fin (N+2)) : Function.Injective (pad v b) := by
  intro x y h
  funext i
  simpa using congrFun h (baseIndex v b i)

theorem pad_mem {K : Cx (N+2)} {v : Fin (N+3)} {b : Fin (N+2)} {x : Fin (N+1) → ℝ}
    (hx : x ∈ (deletion K v b).space) : pad v b x ∈ K.space := by
  have hsimplex : pad v b x ∈ Simplex (N+2) := by
    constructor
    · refine (Fin.forall_iff_succAbove v).2 ⟨by simp, (Fin.forall_iff_succAbove b).2 ⟨by simp, ?_⟩⟩
      intro i
      change 0 ≤ pad v b x (baseIndex v b i)
      simpa only [pad_base] using hx.1 i
    · rw [sum_split v b]; simpa only [pad_apex, pad_second, pad_base, zero_add] using hx.2.1
  refine ⟨hsimplex.1, hsimplex.2, K.down_closed _ hx.2.2 _ ?_ (supp_nonempty_of_mem_Simplex hsimplex)⟩
  intro j hj
  by_cases hv : j = v
  · subst j
    exact (mem_supp.mp hj (pad_apex v b x)).elim
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hv
  by_cases hb : j = b
  · subst j
    exact (mem_supp.mp hj (pad_second v b x)).elim
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hb
  exact Finset.mem_map.mpr ⟨i, mem_supp.mpr (by simpa only [pad_base] using
    (mem_supp.mp hj : pad v b x (baseIndex v b i) ≠ 0)), rfl⟩

private theorem normalized_mem {K : Cx (N+2)} {v : Fin (N+3)} {b : Fin (N+2)}
    {x : Fin (N+3) → ℝ} (hx : x ∈ K.space) (hs : 0 < sideWt (baseIndex v b) x) :
    sideNorm (baseIndex v b) x ∈ (deletion K v b).space := by
  have hn := sideNorm_mem (baseIndex v b) ⟨hx.1, hx.2.1⟩ hs
  refine ⟨hn.1, hn.2, K.down_closed _ hx.2.2 _ ?_ (supp_nonempty_of_mem_Simplex hn).map⟩
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
  exact mem_supp_sideNorm _ hi

private theorem apex_zero {K : Cx (N+2)} {v : Fin (N+3)} {b : Fin (N+2)}
    (h : {v, v.succAbove b} ∉ K.faces) {x : Fin (N+3) → ℝ} (hx : x ∈ K.space) :
    x v = 0 ∨ x (v.succAbove b) = 0 := by
  by_contra! hz
  apply h
  exact K.down_closed _ hx.2.2 _ (by simp [Finset.insert_subset_iff, mem_supp, hz.1, hz.2]) (by simp)

private def withHeight (p : Point D) (t : ℝ) : Point (D+1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => p i) t)

private def positions (v : Fin (N+3)) (b : Fin (N+2)) (p : Fin (N+1) → Point D) :
    Fin (N+3) → Point (D+1) :=
  insertTwo v b (withHeight 0 1) (withHeight 0 (-1)) (fun i => withHeight (p i) 0)

private theorem barycentric_coord {n d : ℕ} (p : Fin n → Point d) (x : Fin n → ℝ) (j : Fin d) :
    (∑ i, x i • p i) j = ∑ i, x i * p i j := by
  change (EuclideanSpace.proj j) (∑ i, x i • p i) = _
  rw [map_sum]
  simp

private theorem height (v : Fin (N+3)) (b : Fin (N+2)) (p : Fin (N+1) → Point D)
    (x : Fin (N+3) → ℝ) :
    (∑ i, x i • positions v b p i) (Fin.last D) = x v - x (v.succAbove b) := by
  rw [barycentric_coord, sum_split v b]
  simp [positions, withHeight, insertTwo, baseIndex, sub_eq_add_neg]

private theorem horizontal (v : Fin (N+3)) (b : Fin (N+2)) (p : Fin (N+1) → Point D)
    (x : Fin (N+3) → ℝ) (j : Fin D) :
    (∑ i, x i • positions v b p i) j.castSucc = (∑ i, x (baseIndex v b i) • p i) j := by
  rw [barycentric_coord, sum_split v b, barycentric_coord]
  simp [positions, withHeight, insertTwo, baseIndex]

private theorem affine_sideNorm (e : Fin (N+1) → Fin (N+3))
    (p : Fin (N+1) → Point D) (x : Fin (N+3) → ℝ) :
    ∑ i, (sideNorm e x) i • p i = (sideWt e x)⁻¹ • ∑ i, x (e i) • p i := by
  simp [sideNorm, Finset.smul_sum, smul_smul]

/-- Place the two endpoints of a missing edge at opposite heights over an affine embedding
of the deletion. The last coordinate recovers both apex weights since at most one is nonzero. -/
theorem extend {K : Cx (N+2)} {v : Fin (N+3)} {b : Fin (N+2)}
    (h : {v, v.succAbove b} ∉ K.faces) (base : EmbedsLinearly (deletion K v b) D) :
    EmbedsLinearly K (D+1) := by
  obtain ⟨p, hp⟩ := base
  refine ⟨positions v b p, ?_⟩
  intro x hx y hy heq
  have hh : x v - x (v.succAbove b) = y v - y (v.succAbove b) := by
    simpa only [height] using congrArg (fun q : Point (D+1) => q (Fin.last D)) heq
  have apex : x v = y v ∧ x (v.succAbove b) = y (v.succAbove b) := by
    rcases apex_zero h hx with hxv | hxb <;> rcases apex_zero h hy with hyv | hyb <;>
      constructor <;> linarith [hx.1 v, hx.1 (v.succAbove b), hy.1 v, hy.1 (v.succAbove b)]
  let e := baseIndex v b
  have hw : sideWt e x = sideWt e y := by
    have hsum := hx.2.1.trans hy.2.1.symm
    rw [sum_split v b, sum_split v b, apex.1, apex.2] at hsum
    exact add_left_cancel (add_left_cancel hsum)
  have hxy : ∑ i, x (e i) • p i = ∑ i, y (e i) • p i := by
    ext j
    simpa only [horizontal] using congrArg (fun q : Point (D+1) => q j.castSucc) heq
  apply funext
  refine (Fin.forall_iff_succAbove v).2 ⟨apex.1, (Fin.forall_iff_succAbove b).2 ⟨apex.2, ?_⟩⟩
  change ∀ i, x (e i) = y (e i)
  rcases (sideWt_nonneg e ⟨hx.1, hx.2.1⟩).eq_or_lt with hz | hpos
  · have zx := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx.1 (e i))).mp hz.symm
    have zy := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy.1 (e i))).mp (hw.symm.trans hz.symm)
    exact fun i => (zx i (Finset.mem_univ i)).trans (zy i (Finset.mem_univ i)).symm
  · have hnorm : sideNorm e x = sideNorm e y := by
      apply hp (normalized_mem hx hpos) (normalized_mem hy (hw ▸ hpos))
      change ∑ i, sideNorm e x i • p i = ∑ i, sideNorm e y i • p i
      rw [affine_sideNorm, affine_sideNorm, hw, hxy]
    intro i
    have hi := congrFun hnorm i
    simp only [sideNorm, Pi.smul_apply, smul_eq_mul, ← hw] at hi
    exact mul_left_cancel₀ (inv_ne_zero hpos.ne') hi

end FewVertices.MissingEdge
