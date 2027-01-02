import SphericalRips.RipsPentRec
import SphericalRips.RipsLawInit
import SphericalRips.RipsThresholdBridge

/-!
# Pentagon-free laws deform to the initial stratum (Proposition `prop:nopent`)

Manuscript, Section `sec:second`, Proposition `prop:nopent`, proved here for the non-merging
balanced law spaces `B'⁰_N = BLaw (n + 1) N _ PentFreePts` (the manuscript states it for the
merging spaces `B⁰_N`): for `n ≥ 2`, `ζ_n < a ≤ b < ζ_{n-1}` and `N ≥ d + 1`,

* the inclusion `B'⁰_N(a) ↪ B'⁰_N(b)` is a homotopy equivalence (`pentFree_descent`, module
  `RipsPentAdm`);
* `R⁰ : B'⁰_N(b) → Q_d` is a homotopy equivalence (`recZero_homotopyEquiv`).

Proof, as in the manuscript: for `a` close to `ζ_n` (below `r*_n`) there are no pentagons at all
(Theorem `thm:pent`, `pentagonBound`), so `B'⁰_N(a) = B'_N(a)` (`bLawCondHomeo`). There the
inclusion `Q_d ↪ B'_N(a)` is a homotopy equivalence (Proposition `prop:initial`,
`bLaw_initial_retract`), and `R⁰` is a retraction of it (`recF_simplexTup`: `R⁰` of the uniform
law on an inscribed regular simplex is that simplex), hence a homotopy equivalence. The maps
`R⁰` commute with the inclusions (`recZero_mono`), and the descent gives the level `b`.

The manuscript's identification `R⁰ = R` with the recovery of Proposition `prop:initial` is not
needed: a retraction of a homotopy equivalence is a homotopy inverse.

* `BLaw.cond`, `bLawCondHomeo`: law spaces for two conditions that agree on the band are
  homeomorphic;
* `hequiv_of_homotopic`: a map homotopic to a homotopy equivalence is one;
* `pentFree_of_lt_rStar`: below `r*_n` every tuple of the band is pentagon-free.
-/

noncomputable section

open Finset Topology Filter Real
open scoped RealInnerProductSpace
open TopComb TopComb.CriticalSphere TopComb.Rips.Plateau TopComb.Discontinuity

namespace SphericalRips.Law

/-! ## Changing the condition -/

section Cond

variable {m N : ℕ} {α : ℝ} {C C' : Finset (Eu m) → Prop}

/-- The identity on weighted tuples, from condition `C` to a weaker condition `C'`. -/
def balLabCond (h : ∀ x ∈ bandTup m (Fin N) α, C (univ.image x) → C' (univ.image x)) :
    C(BalLab m N α C, BalLab m N α C') :=
  ⟨fun z => ⟨z.1, z.2.1, h _ z.2.1 z.2.2.1, z.2.2.2⟩, by fun_prop⟩

/-- The inclusion `B'^C_N ↪ B'^{C'}_N` for a weaker condition `C'`. -/
def BLaw.cond (h : ∀ x ∈ bandTup m (Fin N) α, C (univ.image x) → C' (univ.image x)) :
    C(BLaw m N α C, BLaw m N α C') :=
  BLaw.lift ((⟨BLaw.mk, BLaw.continuous_mk⟩ : C(BalLab m N α C', BLaw m N α C')).comp
    (balLabCond h)) fun _ _ hk => BLaw.mk_eq_mk_iff.mpr hk

@[simp] theorem BLaw.cond_mk (h : ∀ x ∈ bandTup m (Fin N) α, C (univ.image x) →
    C' (univ.image x)) (z : BalLab m N α C) : BLaw.cond h (BLaw.mk z) = BLaw.mk (balLabCond h z) :=
  rfl

/-- Law spaces for conditions that agree on the band are homeomorphic. -/
def bLawCondHomeo (h : ∀ x ∈ bandTup m (Fin N) α, (C (univ.image x) ↔ C' (univ.image x))) :
    BLaw m N α C ≃ₜ BLaw m N α C' where
  toFun := BLaw.cond fun x hx => (h x hx).mp
  invFun := BLaw.cond fun x hx => (h x hx).mpr
  left_inv q := by
    induction q using BLaw.ind with
    | h z => rfl
  right_inv q := by
    induction q using BLaw.ind with
    | h z => rfl
  continuous_toFun := (BLaw.cond _).continuous
  continuous_invFun := (BLaw.cond _).continuous

end Cond

/-! ## Homotopy equivalences -/

/-- A map homotopic to a homotopy equivalence is a homotopy equivalence. -/
theorem hequiv_of_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (g : C(X, Y)) (h : g.Homotopic e.toFun) :
    ∃ e' : ContinuousMap.HomotopyEquiv X Y, e'.toFun = g :=
  ⟨⟨g, e.invFun, ((ContinuousMap.Homotopic.refl e.invFun).comp h).trans e.left_inv,
    (h.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv⟩, rfl⟩

/-! ## `R⁰` on uniform laws of regular simplices -/

section Simplex

variable {n N : ℕ} {α : ℝ}

/-- The vertex index of a point of a labelled regular simplex. -/
def vertIdx (b : LabelledSimplex n (Fin (n + 2))) (v : Eu (n + 1)) : Fin (n + 2) := by
  classical
  exact if h : ∃ i, (b.vertex i : Eu (n + 1)) = v then Classical.choose h else 0

theorem vertIdx_vertex (b : LabelledSimplex n (Fin (n + 2))) (i : Fin (n + 2)) :
    vertIdx b (b.vertex i) = i := by
  classical
  have h : ∃ j, (b.vertex j : Eu (n + 1)) = b.vertex i := ⟨i, rfl⟩
  simp only [vertIdx, h, dite_true]
  exact b.vertex_injective (AngSphere.ext (Classical.choose_spec h))

/-- The uniform law of a regular simplex is pentagon-free: it has fewer than `d + 3` points. -/
theorem pentFree_simplexTup (b : LabelledSimplex n (Fin (n + 2))) :
    PentFreePts (univ.image (simplexTup (N := N) b).1) := by
  classical
  intro T hT hc
  have hsub : univ.image (simplexTup (N := N) b).1 ⊆
      univ.image fun i => (b.vertex i : Eu (n + 1)) := by
    intro v hv
    obtain ⟨j, -, rfl⟩ := mem_image.mp hv
    obtain ⟨i, hi⟩ := exists_vertex_simplexTup b j
    exact mem_image.mpr ⟨i, mem_univ _, hi.symm⟩
  have := card_le_card (hT.trans hsub)
  have h2 := card_image_le (s := (univ : Finset (Fin (n + 2))))
    (f := fun i => (b.vertex i : Eu (n + 1)))
  rw [card_univ, Fintype.card_fin] at h2
  omega

theorem simplexTup_mem_pentFree (hN : n + 2 ≤ N) (hα : 1 / ((n : ℝ) + 1) ≤ α)
    (b : LabelledSimplex n (Fin (n + 2))) :
    simplexTup (N := N) b ∈ balLab (n + 1) N α PentFreePts := by
  obtain ⟨h1, -, h3⟩ := simplexTup_mem hN hα b
  exact ⟨h1, pentFree_simplexTup b, h3⟩

/-- The tight frame identity of an inscribed regular simplex. -/
theorem vertex_tight (b : LabelledSimplex n (Fin (n + 2))) (u : Eu (n + 1)) :
    ∑ k, ⟪(b.vertex k : Eu (n + 1)), u⟫ • (b.vertex k : Eu (n + 1)) =
      (1 + 1 / ((n + 1 : ℕ) : ℝ)) • u := by
  classical
  have h := sum_inner_smul_of_regular (by simp) (b.isRegularSphereSimplex (card_fin_vert n)) u
  rw [sum_image fun i _ j _ hij => b.vertex_injective hij, finrank_sphereAmbient] at h
  rw [← h]
  exact sum_congr rfl fun k _ => by rw [real_inner_comm]

/-- **`R⁰` of the uniform law on an inscribed regular simplex is that simplex.** -/
theorem recF_simplexTup (hα : BandParam (n + 1) α) (hN : n + 2 ≤ N)
    (b : LabelledSimplex n (Fin (n + 2))) (z : BalLab (n + 1) N α PentFreePts)
    (hz : z.1 = simplexTup b) :
    recF hα z = LabelledSimplex.law (card_fin_vert n) b := by
  classical
  set x := z.1.1 with hx
  set p := z.1.2 with hp
  have hxz : x = (simplexTup (N := N) b).1 := by rw [hx, hz]
  have hpz : p = (simplexTup (N := N) b).2 := by rw [hp, hz]
  set c : Fin N → Fin (n + 2) := vertIdx b ∘ x with hc
  -- the support is the first `n + 2` labels, where `c` is the label
  have hS : spt univ p = univ.image (Fin.castLE hN) := by
    ext j
    rw [mem_spt, mem_image]
    simp only [mem_univ, true_and, hpz, simplexTup]
    constructor
    · intro h
      have hj : j.1 < n + 2 := by by_contra hj; exact h (by simp [hj])
      exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      simp only [Fin.val_castLE, i.2, ite_true]
      exact (vw_pos n).ne'
  have hcS : ∀ i : Fin (n + 2), c (Fin.castLE hN i) = i := fun i => by
    simp only [hc, Function.comp_apply, hxz, simplexTup_fst_castLE, vertIdx_vertex]
  have hcard : (spt univ p).card = n + 2 := by
    rw [hS, card_image_of_injective _ (Fin.castLE_injective hN), card_univ, Fintype.card_fin]
  have hNz := hα.noSmall z.2.1 univ
  have hbasis : IsPosBasis x (spt univ p) :=
    (isPosBasis_iff_of_noSmall hNz (subset_univ _)).mpr ⟨hcard, p, isBal_spt z.2.2.2⟩
  have htr : IsTrans c (spt univ p) := by
    refine ⟨hcard, fun i hi j hj hij => ?_⟩
    rw [hS, coe_image] at hi hj
    obtain ⟨i', -, rfl⟩ := hi
    obtain ⟨j', -, rfl⟩ := hj
    rw [hcS, hcS] at hij; rw [hij]
  have hcol : SptCol x p c := by
    refine ⟨fun B hB => ⟨fun h => ?_, fun h => ?_⟩, fun k => ⟨Fin.castLE hN k, ?_, hcS k⟩⟩
    · rwa [eq_of_subset_of_card_le hB (by rw [h.card, hcard])]
    · rwa [eq_of_subset_of_card_le hB (by rw [h.1, hcard])]
    · rw [hS]; exact mem_image_of_mem _ (mem_univ k)
  rw [recF_eq hα z hcol]
  -- the recovered simplex is `b`
  have hmass : ∀ k, colMass c p k = vw n := fun k => by
    simp only [colMass, hc, Function.comp_apply, hxz, hpz]
    rw [sum_simplexTup hN b (fun a => if vertIdx b a.1 = k then a.2 else 0) (fun _ => by simp)]
    simp [vertIdx_vertex]
  have hmom : ∀ k, colMom c x p k = vw n • (b.vertex k : Eu (n + 1)) := fun k => by
    simp only [colMom, hc, Function.comp_apply, hxz, hpz]
    rw [sum_simplexTup hN b (fun a => if vertIdx b a.1 = k then a.2 • a.1 else 0)
      (fun _ => by simp)]
    simp [vertIdx_vertex]
  have hmean : ∀ k, colMean c x p k = b.vertex k := fun k => by
    rw [colMean, hmass, hmom, smul_smul, inv_mul_cancel₀ (vw_pos n).ne', one_smul]
  have hcen : colCen c x p = fun k => (b.vertex k : Eu (n + 1)) := by
    funext k
    simp only [colCen, hmean, b.sum_vertex (card_fin_vert n), smul_zero, sub_zero]
  have hrec : recVec c x p = fun k => (b.vertex k : Eu (n + 1)) := by
    rw [recVec, hcen]
    exact frameRegU_eq_self (m := n + 1) (by omega) (vertex_tight b)
  congr 1
  refine LabelledSimplex.ext fun k => AngSphere.ext ?_
  rw [mkLab_vertex, hrec]

end Simplex

/-! ## Proposition `prop:nopent` -/

section NoPent

variable {n N : ℕ}

/-- Below `r*_n` every tuple of the band is pentagon-free (Theorem `thm:pent`). -/
theorem pentFree_of_lt_rStar (hn : 2 ≤ n) {a : ℝ} (ha : zeta n < a) (har : a < rStar n)
    {x : Fin N → Eu (n + 1)} (hx : x ∈ bandTup (n + 1) (Fin N) (-cos a)) :
    PentFreePts (univ.image x) := by
  have hn1 : 1 ≤ n := by omega
  have hlt : -cos a < alphaStar n := by
    have hr := rStar_lt_pi hn1
    have hc : cos (rStar n) < cos a :=
      cos_lt_cos_of_nonneg_of_le_pi ((arccos_nonneg _).trans ha.le) hr.le har
    rw [cos_rStar hn1] at hc; linarith
  refine pentFree_of_bound (pentagonBound hn) (fun v hv => ?_) hlt fun v hv w hw hvw => ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact hx.1 i
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    obtain ⟨j, -, rfl⟩ := mem_image.mp hw
    exact hx.2 i j fun e => hvw (by rw [e])

/-- **Proposition `prop:nopent`, second assertion.** For `n ≥ 2`, `ζ_n < b < ζ_{n-1}` and
`N ≥ d + 1`, the recovery `R⁰ : B'⁰_N(b) → Q_d` on the non-merging balanced law space
`B'⁰_N(b) = BLaw (n + 1) N (-cos b) PentFreePts` is a homotopy equivalence. -/
theorem recZero_homotopyEquiv (hn : 2 ≤ n) {b : ℝ} (hb1 : zeta n < b) (hb2 : b < zeta (n - 1))
    (hN : n + 2 ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos b) PentFreePts) (SimplexSpace n),
      e.toFun = recZero (bandParam_of_mem (by omega) hb1 hb2) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨ε, hε, -, hret⟩ := bLaw_initial_retract hn1
  have hζr := zeta_lt_rStar hn1
  set δ := min ε ((rStar n - zeta n) / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by linarith)
  set a := min b (zeta n + δ) with ha
  have ha1 : zeta n < a := lt_min hb1 (by linarith)
  have hab : a ≤ b := min_le_left _ _
  have hδε : δ ≤ ε := min_le_left _ _
  have hδr : δ ≤ (rStar n - zeta n) / 2 := min_le_right _ _
  have haδ : a ≤ zeta n + δ := min_le_right _ _
  have haε : a ≤ zeta n + ε := by linarith
  have har : a < rStar n := by linarith
  have haπ : a ≤ π := (hab.trans hb2.le).trans (arccos_le_pi _)
  have hαa := bandParam_of_mem hn1 ha1 (lt_of_le_of_lt hab hb2)
  have hαb := bandParam_of_mem hn1 hb1 hb2
  -- at level `a` all laws are pentagon-free
  let H : BLaw (n + 1) N (-cos a) PentFreePts ≃ₜ BLaw (n + 1) N (-cos a) fun _ => True :=
    bLawCondHomeo fun x hx => ⟨fun _ => trivial, fun _ => pentFree_of_lt_rStar hn ha1 har hx⟩
  let r : C(BLaw (n + 1) N (-cos a) (fun _ => True), SimplexSpace n) :=
    (recZero hαa).comp ⟨H.symm, H.symm.continuous⟩
  have hr : ∀ P, r (simplexIncl hN (one_div_le_neg_cos ha1.le haπ) P) = P := by
    intro P
    obtain ⟨bs, rfl⟩ := LabelledSimplex.law_surjective (card_fin_vert n) P
    rw [simplexIncl_law]
    exact recF_simplexTup hαa hN bs _ rfl
  obtain ⟨e₁, he₁⟩ := hret a ha1.le haε haπ N hN r hr
  -- `R⁰` at level `a`
  have hea : ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos a) PentFreePts)
      (SimplexSpace n), e.toFun = recZero hαa := by
    refine ⟨H.toHomotopyEquiv.trans e₁, ?_⟩
    change e₁.toFun.comp H.toHomotopyEquiv.toFun = recZero hαa
    rw [he₁]
    refine ContinuousMap.ext fun q => ?_
    simp [r]
  obtain ⟨ea, hea⟩ := hea
  -- descent from `a` to `b`
  obtain ⟨e₂, he₂⟩ := pentFree_descent hn1 ha1 hab hb2 N
  refine hequiv_of_homotopic (e₂.symm.trans ea) (recZero hαb) ?_
  change (recZero hαb).Homotopic (ea.toFun.comp e₂.invFun)
  rw [hea, ← recZero_mono hαa hαb (neg_cos_le_of_le (pos_of_zeta_lt ha1).le hab
    (lt_pi_of_lt_zeta hb2).le), ContinuousMap.comp_assoc]
  have := (ContinuousMap.Homotopic.refl (recZero hαb)).comp e₂.right_inv
  rw [he₂] at this
  simpa using this.symm

/-- **Proposition `prop:nopent`** (both assertions), for the non-merging balanced law spaces
`B'⁰_N = BLaw (n + 1) N _ PentFreePts` in place of the manuscript's `B⁰_N`. -/
theorem nopent (hn : 2 ≤ n) {a b : ℝ} (ha : zeta n < a) (hab : a ≤ b) (hb : b < zeta (n - 1))
    (hN : n + 2 ≤ N) :
    (∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos a) PentFreePts)
        (BLaw (n + 1) N (-cos b) PentFreePts),
      e.toFun = BLaw.mono (neg_cos_le_of_le (pos_of_zeta_lt ha).le hab
        (lt_pi_of_lt_zeta hb).le)) ∧
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos b) PentFreePts) (SimplexSpace n),
      e.toFun = recZero (bandParam_of_mem (by omega) (lt_of_lt_of_le ha hab) hb) :=
  ⟨pentFree_descent (by omega) ha hab hb N,
    recZero_homotopyEquiv hn (lt_of_lt_of_le ha hab) hb hN⟩

end NoPent

end SphericalRips.Law
