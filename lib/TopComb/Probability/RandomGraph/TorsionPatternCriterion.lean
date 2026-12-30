module

public import TopComb.Probability.RandomGraph.TorsionRandomModel
public import Mathlib.Data.ZMod.Basic

/-!
# A criterion for torsion of prime order

A *ridge pattern* of dimension `d` is a finite family of sets with `d + 1` labels, its facets, and a
finite family of sets with `d` labels, its interior ridges, such that every facet contains an
interior ridge. It *detects* `ℓ` if the block of the boundary matrix with the interior ridges as
rows and the facets as columns has trivial kernel over the integers and nontrivial kernel modulo
`ℓ`; this holds if the block is square and its determinant is `± ℓ`.

A placement of the labels in the vertex set of a complex `Y` with complete `(d - 1)`-skeleton is
*isolated* if the images of the facets belong to `Y` and no other facet of `Y` contains the image of
an interior ridge. The other facets are the exterior ones. A kernel vector `z` modulo `ℓ` gives the
cycle `w = ∂z`, whose support contains no interior ridge.

* `exists_redHom_of_filled`: if the pattern is isolated and `w` is a combination modulo `ℓ` of
  boundaries of exterior facets, then the simplicial homology in degree `d - 1` has a nonzero class
  that is annihilated by `ℓ`;
* `hasOrder_of_filled`: for a prime `ℓ` and `d ≥ 2` the group `H_{d-1}(Y; ℤ)` has an element of
  order `ℓ`.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain TopComb.Expansion

namespace TopComb.LinialMeshulam

/-- A pattern of facets with `d + 1` labels and interior ridges with `d` labels, such that every
facet contains an interior ridge. -/
structure RidgePattern (Λ : Type) (d : ℕ) where
  /-- The facets of the pattern. -/
  facets : Finset (Finset Λ)
  /-- The interior ridges of the pattern. -/
  ridges : Finset (Finset Λ)
  card_facets : ∀ T ∈ facets, #T = d + 1
  card_ridges : ∀ r ∈ ridges, #r = d
  exists_ridge : ∀ T ∈ facets, ∃ r ∈ ridges, r ⊆ T

namespace RidgePattern

variable {Λ : Type} {d : ℕ}

/-- The block of the boundary matrix with the interior ridges as rows and the facets as columns has
trivial kernel over the integers. -/
def IntegralKernelTrivial [LinearOrder Λ] (P : RidgePattern Λ d) : Prop :=
  ∀ c : Finset Λ →₀ ℤ, (∀ T, c T ≠ 0 → T ∈ P.facets) → (∀ r ∈ P.ridges, bd ℤ c r = 0) → c = 0

/-- A nonzero vector in the kernel modulo `ℓ` of the block of the boundary matrix with the interior
ridges as rows and the facets as columns. -/
structure IsModularKernel [LinearOrder Λ] (P : RidgePattern Λ d) {ℓ : ℕ}
    (z : Finset Λ →₀ ZMod ℓ) : Prop where
  supported : ∀ T, z T ≠ 0 → T ∈ P.facets
  ne_zero : z ≠ 0
  bd_eq_zero : ∀ r ∈ P.ridges, bd (ZMod ℓ) z r = 0

variable {V : Type}

/-- The placement `φ` of the pattern is isolated in the family of facets `Y`: the images of the
facets belong to `Y`, and no other member of `Y` contains the image of an interior ridge. -/
def IsolatedIn (P : RidgePattern Λ d) (φ : Λ ↪ V) (Y : Set (Finset V)) : Prop :=
  (∀ T ∈ P.facets, T.map φ ∈ Y) ∧
    ∀ θ ∈ Y, (∃ r ∈ P.ridges, r.map φ ⊆ θ) → ∃ T ∈ P.facets, T.map φ = θ

/-- The chain `w` is a linear combination of boundaries of exterior facets: facets in `Y` that
contain no image of an interior ridge. -/
def FilledIn [LinearOrder V] {R : Type} [CommRing R] (P : RidgePattern Λ d) (φ : Λ ↪ V)
    (Y : Set (Finset V)) (w : Finset V →₀ R) : Prop :=
  ∃ c : Finset V →₀ R, bd R c = w ∧
    ∀ θ, c θ ≠ 0 → θ ∈ Y ∧ #θ = d + 1 ∧ ∀ r ∈ P.ridges, ¬ r.map φ ⊆ θ

end RidgePattern

section ChainMaps

variable {Λ V : Type} [LinearOrder Λ] [LinearOrder V] {R : Type} [CommRing R]

/-- The orientation sign of the image of a simplex. -/
def imageSign (R : Type) [CommRing R] (φ : Λ ↪ V) (s : Finset Λ) : R :=
  oriented R ((s.sort (· ≤ ·)).map φ) (s.map φ)

omit [LinearOrder V] in
private theorem sort_map_nodup (φ : Λ ↪ V) (s : Finset Λ) :
    ((s.sort (· ≤ ·)).map φ).Nodup := (Finset.sort_nodup _ _).map φ.injective

private theorem sort_map_toFinset (φ : Λ ↪ V) (s : Finset Λ) :
    ((s.sort (· ≤ ·)).map φ).toFinset = s.map φ := by
  ext v; simp

theorem imageSign_mul_self (φ : Λ ↪ V) (s : Finset Λ) :
    imageSign R φ s * imageSign R φ s = 1 := by
  unfold imageSign
  rw [← sort_map_toFinset]
  rcases oriented_apply_toFinset_eq_or R (sort_map_nodup φ s) with h | h <;> rw [h] <;> ring

theorem chainMap_single_map (φ : Λ ↪ V) (s : Finset Λ) (a : R) :
    chainMap R φ (Finsupp.single s a) = Finsupp.single (s.map φ) (a * imageSign R φ s) := by
  rw [chainMap_single, oriented_eq_smul, sort_map_toFinset, smul_smul, Finsupp.smul_single,
    smul_eq_mul, mul_one, imageSign]

/-- The coefficient of the image chain at the image of a simplex. -/
theorem chainMap_apply_map (φ : Λ ↪ V) (c : Finset Λ →₀ R) (s : Finset Λ) :
    chainMap R φ c (s.map φ) = c s * imageSign R φ s := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, add_mul]
  | single t a =>
    rw [chainMap_single_map, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : t = s
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right fun h' => h (Finset.map_injective φ h'), zero_mul]

/-- An image chain is supported on images of simplices. -/
theorem exists_of_chainMap_apply_ne_zero (φ : Λ ↪ V) (c : Finset Λ →₀ R) {θ : Finset V}
    (h : chainMap R φ c θ ≠ 0) : ∃ s, c s ≠ 0 ∧ s.map φ = θ := by
  classical
  by_contra! hn
  apply h
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [chainMap_single_map, Finsupp.single_apply, ite_eq_right (hn s (Finsupp.mem_support_iff.1 hs))]

end ChainMaps

section Reduction

variable {V : Type}

/-- A chain modulo `ℓ` has an integral lift with the same support. -/
theorem exists_integral_lift {ℓ : ℕ} [NeZero ℓ] (c : Finset V →₀ ZMod ℓ) :
    ∃ a : Finset V →₀ ℤ, (∀ s, ((a s : ℤ) : ZMod ℓ) = c s) ∧ ∀ s, a s ≠ 0 → c s ≠ 0 := by
  refine ⟨Finsupp.mapRange (fun x : ZMod ℓ => (x.val : ℤ)) (by simp) c, fun s => ?_,
    fun s hs h => ?_⟩
  · rw [Finsupp.mapRange_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Finsupp.mapRange_apply, h] at hs
    simp at hs

/-- An integral chain whose coefficients vanish modulo `ℓ` is a multiple of `ℓ`. -/
theorem exists_quotient_chain {ℓ : ℕ} (x : Finset V →₀ ℤ) (hx : ∀ s, ((x s : ℤ) : ZMod ℓ) = 0) :
    ∃ y : Finset V →₀ ℤ, x = (ℓ : ℤ) • y := by
  refine ⟨Finsupp.mapRange (fun a : ℤ => a / ℓ) (by simp) x, ?_⟩
  ext s
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (hx s))).symm

variable [LinearOrder V]

theorem intCast_bdFace (ℓ : ℕ) (s t : Finset V) :
    ((bdFace ℤ s t : ℤ) : ZMod ℓ) = bdFace (ZMod ℓ) s t := by
  rw [bdFace_apply, bdFace_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [sgn]

/-- The boundary commutes with reduction modulo `ℓ`. -/
theorem intCast_bd {ℓ : ℕ} (a : Finset V →₀ ℤ) (c : Finset V →₀ ZMod ℓ)
    (h : ∀ s, ((a s : ℤ) : ZMod ℓ) = c s) (t : Finset V) :
    ((bd ℤ a t : ℤ) : ZMod ℓ) = bd (ZMod ℓ) c t := by
  classical
  have key : c = Finsupp.mapRange (Int.castRingHom (ZMod ℓ)) (map_zero _) a := by
    ext s; simp [h]
  subst key
  clear h
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, Finsupp.add_apply, Int.cast_add, ha, hb, Finsupp.mapRange_add (by simp), map_add,
      Finsupp.add_apply]
  | single s x =>
    rw [bd_single, Finsupp.mapRange_single, bd_single, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, Int.cast_mul, intCast_bdFace]
    rfl

/-- If `ℓ b` is the boundary of a chain of the complex and `b` is not, then `b` gives a nonzero
homology class that is annihilated by `ℓ`. -/
theorem redHom_torsion_of_boundary {S : Set (Finset V)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (n : ℕ)
    {ℓ : ℤ} (hℓ : ℓ ≠ 0) (z b : Finset V →₀ ℤ) (hz : supp ℤ S (n + 2) z) (hb : bd ℤ z = ℓ • b)
    (hn : ∀ w : Finset V →₀ ℤ, supp ℤ S (n + 2) w → bd ℤ w ≠ b) :
    ∃ u : RedHom ℤ S n, u ≠ 0 ∧ ℓ • u = 0 := by
  have hsup : supp ℤ S (n + 1) b := by
    have hh : supp ℤ S (n + 1) (bd ℤ z) := supp_bd ℤ hS hz
    rw [supp_iff] at hh ⊢
    intro s hs
    apply hh s
    rw [hb, Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero hℓ hs
  have hcycle : bd ℤ b = 0 := by
    have hh := congrArg (bd ℤ) hb
    rw [bd_bd, map_smul] at hh
    ext s
    have hs := DFunLike.congr_fun hh s
    rw [Finsupp.smul_apply, smul_eq_mul] at hs
    exact (mul_eq_zero.1 hs.symm).resolve_left hℓ
  let c : cycles ℤ S n := ⟨b, mem_cycles.2 ⟨hsup, hcycle⟩⟩
  refine ⟨homClass ℤ S n c, ?_, ?_⟩
  · intro h
    obtain ⟨w, hwS, hw⟩ := homClass_eq_zero_iff.1 h
    exact hn w hwS hw
  · rw [← map_smul, homClass_eq_zero_iff]
    exact ⟨z, hz, hb⟩

end Reduction

section Criterion

variable {Λ V : Type} [LinearOrder Λ] [LinearOrder V]

theorem bd_apply_eq_zero_of_not_subset {R : Type} [CommRing R] (c : Finset V →₀ R) (r : Finset V)
    (h : ∀ θ, c θ ≠ 0 → ¬ r ⊆ θ) : bd R c r = 0 := by
  classical
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun θ hθ => ?_
  rw [bd_single, Finsupp.smul_apply, bdFace_apply, Finset.sum_eq_zero, smul_zero]
  intro v _
  rw [ite_eq_right]
  rintro rfl
  exact h θ (Finsupp.mem_support_iff.1 hθ) (Finset.erase_subset _ _)

namespace RidgePattern

variable {n : ℕ} (P : RidgePattern Λ (n + 1)) (φ : Λ ↪ V)

/-- An integral cycle whose support consists of facets of the pattern and of sets that contain no
interior ridge vanishes on the facets of the pattern. -/
theorem cycle_apply_eq_zero (hP : P.IntegralKernelTrivial) (c : Finset V →₀ ℤ) (hc : bd ℤ c = 0)
    (hsupp : ∀ θ, c θ ≠ 0 → (∃ r ∈ P.ridges, r.map φ ⊆ θ) → ∃ T ∈ P.facets, T.map φ = θ)
    {T : Finset Λ} (hT : T ∈ P.facets) : c (T.map φ) = 0 := by
  classical
  let x : Finset Λ →₀ ℤ := ∑ T ∈ P.facets, Finsupp.single T (c (T.map φ) * imageSign ℤ φ T)
  have hx (s : Finset Λ) : x s = if s ∈ P.facets then c (s.map φ) * imageSign ℤ φ s else 0 := by
    simp only [x, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hzero : x = 0 := by
    refine hP x (fun s hs => ?_) fun r hr => ?_
    · by_contra h
      exact hs (by rw [hx, ite_eq_right h])
    · have h1 : bd ℤ (c - chainMap ℤ φ x) (r.map φ) = 0 := by
        refine bd_apply_eq_zero_of_not_subset _ _ fun θ hθ hsub => hθ ?_
        rw [Finsupp.sub_apply]
        by_cases hθ' : ∃ T ∈ P.facets, T.map φ = θ
        · obtain ⟨T, hT, rfl⟩ := hθ'
          rw [chainMap_apply_map, hx, ite_eq_left hT, mul_assoc, imageSign_mul_self, mul_one,
            sub_self]
        · have h2 : c θ = 0 := by
            by_contra h
            exact hθ' (hsupp θ h ⟨r, hr, hsub⟩)
          have h3 : chainMap ℤ φ x θ = 0 := by
            by_contra h
            obtain ⟨s, hs, hsθ⟩ := exists_of_chainMap_apply_ne_zero φ x h
            refine hθ' ⟨s, ?_, hsθ⟩
            by_contra h'
            exact hs (by rw [hx, ite_eq_right h'])
          rw [h2, h3, sub_zero]
      rw [map_sub, hc, zero_sub, Finsupp.neg_apply, neg_eq_zero, bd_chainMap ℤ φ.injective,
        chainMap_apply_map] at h1
      have h4 := congrArg (· * imageSign ℤ φ r) h1
      simpa only [mul_assoc, imageSign_mul_self, mul_one, zero_mul] using h4
  have h := hx T
  rw [hzero, ite_eq_left hT, Finsupp.zero_apply] at h
  have h4 := congrArg (· * imageSign ℤ φ T) h.symm
  simpa only [mul_assoc, imageSign_mul_self, mul_one, zero_mul] using h4

/-- **Criterion for torsion, simplicial form.** Let the pattern be isolated in `Y`, with trivial
integral kernel and a kernel vector `z` modulo `ℓ`. If the image of `∂z` is a combination modulo `ℓ`
of boundaries of exterior facets, then the homology of the complex with the facets `Y` has a nonzero
class in degree `d - 1` that is annihilated by `ℓ`. -/
theorem exists_redHom_of_filled {ℓ : ℕ} [NeZero ℓ] (hP : P.IntegralKernelTrivial)
    {z : Finset Λ →₀ ZMod ℓ} (hz : P.IsModularKernel z) {Y : Set (Finset V)}
    (hY : P.IsolatedIn φ Y) (hfill : P.FilledIn φ Y (chainMap (ZMod ℓ) φ (bd (ZMod ℓ) z))) :
    ∃ u : RedHom ℤ (lmComplex (n + 1) Y) n, u ≠ 0 ∧ (ℓ : ℤ) • u = 0 := by
  classical
  obtain ⟨e, he, heY⟩ := hfill
  let y : Finset V →₀ ZMod ℓ := chainMap (ZMod ℓ) φ z - e
  have hy : bd (ZMod ℓ) y = 0 := by
    rw [map_sub, he, bd_chainMap _ φ.injective, sub_self]
  have hyY (θ : Finset V) (hθ : y θ ≠ 0) : θ ∈ Y ∧ #θ = n + 1 + 1 := by
    by_cases h : e θ = 0
    · have h1 : chainMap (ZMod ℓ) φ z θ ≠ 0 := by
        intro h2
        exact hθ (by rw [Finsupp.sub_apply, h, h2, sub_zero])
      obtain ⟨T, hT, rfl⟩ := exists_of_chainMap_apply_ne_zero φ z h1
      have hT' := hz.supported T hT
      exact ⟨hY.1 T hT', by rw [Finset.card_map, P.card_facets T hT']⟩
    · exact ⟨(heY θ h).1, (heY θ h).2.1⟩
  obtain ⟨a, ha, hasupp⟩ := exists_integral_lift y
  have hsuppa : supp ℤ (lmComplex (n + 1) Y) (n + 2) a := by
    rw [supp_iff]
    intro θ hθ
    have h := hyY θ (hasupp θ hθ)
    exact ⟨Or.inr ⟨h.2, h.1⟩, h.2⟩
  obtain ⟨b, hb⟩ := exists_quotient_chain (ℓ := ℓ) (bd ℤ a) fun s => by
    rw [intCast_bd a y ha, hy, Finsupp.zero_apply]
  refine redHom_torsion_of_boundary (lmComplex_down Y) n (Int.natCast_ne_zero.2 (NeZero.ne ℓ)) a b
    hsuppa hb fun w hw hwb => ?_
  have hc : bd ℤ (a - (ℓ : ℤ) • w) = 0 := by rw [map_sub, map_smul, hwb, hb, sub_self]
  have hsuppc : supp ℤ (lmComplex (n + 1) Y) (n + 2) (a - (ℓ : ℤ) • w) :=
    Submodule.sub_mem _ hsuppa (Submodule.smul_mem _ _ hw)
  rw [supp_iff] at hsuppc
  apply hz.ne_zero
  ext T
  rw [Finsupp.zero_apply]
  by_contra hT
  have hTP := hz.supported T hT
  have h1 := P.cycle_apply_eq_zero φ hP _ hc (fun θ hθ hr => by
    obtain ⟨h1 | h1, h2⟩ := hsuppc θ hθ
    · omega
    · exact hY.2 θ h1.2 hr) hTP
  have h2 : e (T.map φ) = 0 := by
    by_contra h
    obtain ⟨r, hr, hrT⟩ := P.exists_ridge T hTP
    exact (heY _ h).2.2 r hr (Finset.map_subset_map.2 hrT)
  have h3 := congrArg (fun m : ℤ => (m : ZMod ℓ)) h1
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero, Int.cast_zero, ha] at h3
  rw [Finsupp.sub_apply, h2, sub_zero, chainMap_apply_map] at h3
  have h4 := congrArg (· * imageSign (ZMod ℓ) φ T) h3
  simp only [mul_assoc, imageSign_mul_self, mul_one, zero_mul] at h4
  exact hT h4

end RidgePattern

/-- **Criterion for torsion.** Let `d ≥ 2`, let `ℓ` be a prime number, and let a pattern with
trivial integral kernel and with a kernel vector `z` modulo `ℓ` be isolated in `Y`. If the image of
`∂z` is a combination modulo `ℓ` of boundaries of exterior facets, then `H_{d-1}(Y; ℤ)` has an
element of order `ℓ`. -/
theorem hasOrder_of_filled {d ℓ : ℕ} (hd : 2 ≤ d) [Fact ℓ.Prime] (P : RidgePattern Λ d)
    (hP : P.IntegralKernelTrivial) {z : Finset Λ →₀ ZMod ℓ} (hz : P.IsModularKernel z)
    (φ : Λ ↪ V) {Y : Set (Finset V)} (hY : P.IsolatedIn φ Y)
    (hfill : P.FilledIn φ Y (chainMap (ZMod ℓ) φ (bd (ZMod ℓ) z))) : Y ∈ hasOrder V d ℓ := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact hasOrder_of_redHom hd Y (P.exists_redHom_of_filled φ hP hz hY hfill)

end Criterion

end TopComb.LinialMeshulam
