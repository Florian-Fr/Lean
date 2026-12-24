module

public import TopComb.BorsukUlam
public import TopComb.Dimension.NerveMap
public import TopComb.Prescribable.Defs

/-!
# The topological central point theorem

For a map of the `(d + 1)(r − 1)`-simplex into a metric space of dimension at most `d`,
the images of the faces of dimension `d(r − 1)` have a common point.

Suppose the complements of the face images cover the target. Pull a subordinate partition
of unity back to the sphere by squaring coordinates and applying the given map. Weight each
coordinate of the sphere by the total weight of the faces omitting its vertex. At most
`d + 1` faces have positive weight, so at least one weighted coordinate is zero. Borsuk–Ulam
makes all weighted coordinates equal somewhere. At that point the squared coordinates belong
to every face of positive weight, a contradiction.

R. N. Karasev, *A topological central point theorem*, arXiv:1011.1802, Theorem 1.1.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Examples

namespace TopComb.CentralPoint

variable {m d k : ℕ}

/-- Squaring the coordinates maps the unit sphere onto the standard simplex. -/
def square (x : Sphere m) : Fin (m + 1) → ℝ := fun i => (x.val i) ^ 2

theorem square_mem (x : Sphere m) : square x ∈ Simplex m := by
  refine ⟨fun _ => sq_nonneg _, ?_⟩
  simpa [square] using (EuclideanSpace.real_norm_sq_eq x.val).symm

theorem continuous_square : Continuous (square (m := m)) := by
  unfold square
  fun_prop

theorem square_neg (x : Sphere m) : square (-x) = square x := by
  ext i
  change (-x.val i) ^ 2 = _
  exact neg_sq _

/-- At some point of the sphere the support of the squared coordinates lies in every
face of positive weight. The sets `A i` are the omitted vertices of the faces. -/
theorem exists_support {ι : Type*} [Fintype ι]
    (A : ι → Finset (Fin (m + 1))) (ha : ∀ i, (A i).card ≤ k)
    (hm : (d + 1) * k ≤ m)
    (w : ι → Sphere m → ℝ) (hw : ∀ i, Continuous (w i))
    (he : ∀ i x, w i (-x) = w i x) (hn : ∀ i x, 0 ≤ w i x)
    (hs : ∀ x, ∃ s : Finset ι, s.card ≤ d + 1 ∧ ∀ i, i ∉ s → w i x = 0) :
    ∃ x : Sphere m, ∀ i, 0 < w i x → square x ∈ face (A i)ᶜ := by
  classical
  let b (v : Fin (m + 1)) (x : Sphere m) := ∑ i ∈ univ.filter (fun i => v ∈ A i), w i x
  let g (x : Sphere m) (v : Fin (m + 1)) := b v x * x.val v
  have hgc (v : Fin (m + 1)) : Continuous (fun x => g x v) := by
    have hb : Continuous (b v) := continuous_finsetSum _ fun i _ => hw i
    exact hb.mul (by fun_prop)
  have hgo (x : Sphere m) (v : Fin (m + 1)) : g (-x) v = -g x v := by
    have hb : b v (-x) = b v x := sum_congr rfl fun i _ => he i x
    change b v (-x) * (-x.val v) = -(b v x * x.val v)
    rw [hb, mul_neg]
  let f (x : Sphere m) (i : Fin m) := g x i.succ - g x 0
  have hfc : Continuous f := continuous_pi fun i => (hgc i.succ).sub (hgc 0)
  have hfo (x : Sphere m) : f (-x) = -f x := by
    ext i
    simp only [f, Pi.neg_apply, hgo, neg_sub_neg, neg_sub]
  obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd le_rfl hfc hfo
  have heq (v : Fin (m + 1)) : g x v = g x 0 :=
    Fin.cases rfl (fun j => sub_eq_zero.mp (congrFun hx j)) v
  obtain ⟨s, hcard, hout⟩ := hs x
  have hlt : (s.biUnion A).card < (univ : Finset (Fin (m + 1))).card := by
    calc
      _ ≤ ∑ i ∈ s, (A i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ s, k := sum_le_sum fun i _ => ha i
      _ = s.card * k := by rw [sum_const, smul_eq_mul]
      _ ≤ m := (Nat.mul_le_mul_right k hcard).trans hm
      _ < _ := by simp
  obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hb : b v x = 0 := sum_eq_zero fun i hi =>
    hout i fun his => hv (mem_biUnion.mpr ⟨i, his, (mem_filter.mp hi).2⟩)
  have hz (u : Fin (m + 1)) : g x u = 0 :=
    ((heq u).trans (heq v).symm).trans (by unfold g; rw [hb, zero_mul])
  refine ⟨x, fun i hi => ⟨square_mem x, ?_⟩⟩
  intro u hu
  refine mem_compl.mpr fun h => ?_
  have hp : 0 < b u x :=
    hi.trans_le (single_le_sum (fun j _ => hn j x) (mem_filter.mpr ⟨mem_univ i, h⟩))
  have hu0 := (mul_eq_zero.mp (hz u)).resolve_left hp.ne'
  exact (mem_supp.mp hu) (by simp [square, hu0])

end TopComb.CentralPoint

namespace TopComb

open CentralPoint

/-- **Karasev's topological central point theorem** (Theorem 1.1). The map is defined on
the ambient coordinates and need only be continuous on the simplex. -/
theorem topological_central_point {W : Type*} [TopologicalSpace W] [T2Space W]
    [ParacompactSpace W] {d r m : ℕ} (hdim : HasCoveringDimLE W d)
    (hm : m = (d + 1) * (r - 1)) (f : (Fin (m + 1) → ℝ) → W)
    (hf : ContinuousOn f (Simplex m)) :
    ∃ y : W, ∀ σ : Finset (Fin (m + 1)), σ.card = d * (r - 1) + 1 → y ∈ f '' face σ := by
  classical
  let ι := {s : Finset (Fin (m + 1)) // s.card = r - 1}
  let A : ι → Finset (Fin (m + 1)) := Subtype.val
  let g := f ∘ (square (m := m))
  have hg : Continuous g := hf.comp_continuous continuous_square square_mem
  let F (i : ι) := {x : Sphere m | ∀ v ∈ A i, x.val v = 0}
  have hc (i : ι) : IsClosed (F i) := by
    simp only [F, Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  have hface (i : ι) (x : Sphere m) : x ∈ F i ↔ square x ∈ face (A i)ᶜ := by
    constructor
    · intro hx
      exact ⟨square_mem x, fun v hv => mem_compl.mpr fun h =>
        (mem_supp.mp hv) (by simp [square, hx v h])⟩
    · intro hx v hv
      have h : square x v = 0 := notMem_supp.mp fun hu => (mem_compl.mp (hx.2 hu)) hv
      simpa [square] using h
  let U (i : ι) := (g '' F i)ᶜ
  have hu (i : ι) : IsOpen (U i) :=
    ((hc i).isCompact.image hg).isClosed.isOpen_compl
  by_contra! h
  have hcov : ⋃ i, U i = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨σ, hσ, hy⟩ := h y
    have he : σᶜ.card = r - 1 := by
      rw [card_compl, Fintype.card_fin, hσ, hm, add_mul, one_mul]
      omega
    let i : ι := ⟨σᶜ, he⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact hy ⟨square x, by simpa [i, A] using (hface i x).mp hx, rfl⟩
  obtain ⟨ρ, hρ, hsize⟩ := exists_partitionOfUnity_card_finsupport_le hdim U hu hcov
  obtain ⟨x, hx⟩ := exists_support A (fun i => i.property.le) hm.ge
    (fun i => ρ i ∘ g) (fun i => (ρ i).continuous.comp hg)
    (fun i x => by simp [g, square_neg]) (fun i x => ρ.nonneg i (g x))
    (fun x => ⟨ρ.finsupport (g x), hsize _, fun i hi =>
      Classical.byContradiction fun hn => hi ((ρ.mem_finsupport _).mpr hn)⟩)
  obtain ⟨i, hi⟩ := ρ.exists_pos (Set.mem_univ (g x))
  exact (hρ i (subset_tsupport _ hi.ne')) ⟨x, (hface i x).mpr (hx i hi), rfl⟩

end TopComb
