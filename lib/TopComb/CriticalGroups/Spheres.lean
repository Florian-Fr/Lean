module

public import TopComb.CriticalGroups.Basic
public import TopComb.ComplexClasses.ConstructibleSpheres
public import TopComb.LocalHomology.GorensteinStar
public import TopComb.Rigidity.Pseudomanifold
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Critical groups of simplicial spheres

Let `K` be a triangulation of the sphere of dimension `d` with `n` facets. The critical group of `K`
in dimension `d - 1` is cyclic of order `n`. For `d = 1` this is the critical group of a cycle with
`n` vertices.

The proof applies to closed pseudomanifolds without reduced integral homology in degree `d - 1`. The
sum of the facets has a boundary that is divisible by two. As the homology vanishes, there is a
cycle with odd coefficients on the facets, and all its coefficients have the same absolute value,
because neighboring facets are the only facets that contain their common ridge. So there is a cycle
`z` with coefficients `1` and `-1`. The critical group is the quotient of the group of the chains on
the facets by `z` and the coboundaries of the ridges, and the pairing with `z` gives the isomorphism
with `ℤ/n`.

## Main results

* `TopComb.Laplacian.nonempty_criticalGroup_equiv_zmod`: closed pseudomanifolds.
* `TopComb.Laplacian.nonempty_criticalGroup_equiv_zmod_of_homeomorph_sphere`: **spheres.**

## References

* A. M. Duval, C. J. Klivans, J. L. Martin, *Critical groups of simplicial complexes*,
  arXiv:1101.3981, Theorem 4.6.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex

namespace TopComb.Laplacian

open SetChain

variable {α : Type*} [LinearOrder α]

/-- The coefficient of a face of codimension one in the boundary of a face is `1` or `-1`. -/
theorem bdFace_mul_self {t s : Finset α} (h : s ⊆ t) (hc : #t = #s + 1) :
    bdFace ℤ t s * bdFace ℤ t s = 1 := by
  obtain ⟨v, hv, rfl⟩ := exists_eq_insert_iff.2 ⟨h, hc.symm⟩
  rw [bdFace_apply, sum_eq_single v]
  · rw [ite_eq_left (erase_insert hv), sgn_sq]
  · intro u hu huv
    refine ite_eq_right fun h' => ?_
    have h1 : v ∈ (insert v s).erase u := mem_erase.2 ⟨huv.symm, mem_insert_self v s⟩
    exact hv (h' ▸ h1)
  · exact fun h' => (h' (mem_insert_self v s)).elim

theorem subset_of_bdFace_ne_zero {t s : Finset α} (h : bdFace ℤ t s ≠ 0) : s ⊆ t := by
  rw [bdFace_apply] at h
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h
  by_contra hcon
  refine hv (ite_eq_right fun h' => hcon ?_)
  rw [← h']
  exact erase_subset v t

variable [Fintype α] {S : Set (Finset α)} {d : ℕ}

/-- **Critical groups of closed pseudomanifolds**, in terms of the faces. Let every face with `d`
vertices be contained in exactly two faces with `d + 1` vertices, let any two faces with `d + 1`
vertices be connected by a sequence of such faces in which neighbors contain a common face with `d`
vertices, and let every cycle on the faces with `d` vertices be a boundary. If there are `n ≥ 1`
faces with `d + 1` vertices, then the critical group on the faces with `d` vertices is cyclic of
order `n`. -/
theorem nonempty_criticalGroup_equiv_zmod_of_faces (hS : IsLowerSet S)
    (hr : ∀ s ∈ facesFin S d, ∃ a b, a ≠ b ∧ (facesFin S (d + 1)).filter (s ⊆ ·) = {a, b})
    (hconn : ∀ a ∈ facesFin S (d + 1), ∀ b ∈ facesFin S (d + 1), Relation.ReflTransGen
      (fun a b => a ≠ b ∧ b ∈ facesFin S (d + 1) ∧ ∃ s ∈ facesFin S d, s ⊆ a ∧ s ⊆ b) a b)
    (hH : Acyc ℤ S d) (hne : (facesFin S (d + 1)).Nonempty) :
    Nonempty (criticalGroup S d ≃+ ZMod #(facesFin S (d + 1))) := by
  classical
  set F := facesFin S (d + 1) with hF
  have hFmem : ∀ {t}, t ∈ F ↔ t ∈ faces S (d + 1) := mem_facesFin
  -- the boundary at a ridge is the sum over its two facets
  have hbd : ∀ c ∈ Finsupp.supported ℤ ℤ (faces S (d + 1)), ∀ s ∈ facesFin S d, ∀ a b, a ≠ b →
      F.filter (s ⊆ ·) = {a, b} → bd ℤ c s = c a * bdFace ℤ a s + c b * bdFace ℤ b s := by
    intro c hc s hs a b hab hf
    rw [bd_apply_eq_sum hc, ← sum_filter_add_sum_filter_not _ (s ⊆ ·), ← hF, hf, sum_pair hab,
      add_eq_left]
    refine sum_eq_zero fun t ht => ?_
    rw [by_contra fun h => (mem_filter.1 ht).2 (subset_of_bdFace_ne_zero h), mul_zero]
  -- neighbors contain a common ridge and are its only facets
  have hadj : ∀ a ∈ F, ∀ b, (a ≠ b ∧ b ∈ F ∧ ∃ s ∈ facesFin S d, s ⊆ a ∧ s ⊆ b) →
      ∃ s ∈ facesFin S d, F.filter (s ⊆ ·) = {a, b} ∧ bdFace ℤ a s * bdFace ℤ a s = 1 ∧
        bdFace ℤ b s * bdFace ℤ b s = 1 := by
    rintro a ha b ⟨hab, hb, s, hs, hsa, hsb⟩
    obtain ⟨x, y, hxy, hf⟩ := hr s hs
    have h1 : ({a, b} : Finset (Finset α)) ⊆ {x, y} := by
      rw [← hf]
      exact insert_subset (mem_filter.2 ⟨ha, hsa⟩) (singleton_subset_iff.2 (mem_filter.2 ⟨hb, hsb⟩))
    have h2 := eq_of_subset_of_card_le h1 (by rw [card_pair hab, card_pair hxy])
    exact ⟨s, hs, hf.trans h2.symm,
      bdFace_mul_self hsa (by rw [(hFmem.1 ha).2, (mem_facesFin.1 hs).2]),
      bdFace_mul_self hsb (by rw [(hFmem.1 hb).2, (mem_facesFin.1 hs).2])⟩
  obtain ⟨a₀, ha₀⟩ := hne
  have hind : ∀ p : Finset α → Prop, p a₀ → (∀ a ∈ F, ∀ b,
      (a ≠ b ∧ b ∈ F ∧ ∃ s ∈ facesFin S d, s ⊆ a ∧ s ⊆ b) → p a → p b) → ∀ b ∈ F, p b := by
    intro p h0 hstep b hb
    have h1 : b ∈ F ∧ p b := by
      have h2 := hconn a₀ ha₀ b hb
      clear hb
      induction h2 with
      | refl => exact ⟨ha₀, h0⟩
      | tail _ hab ih => exact ⟨hab.2.1, hstep _ ih.1 _ hab ih.2⟩
    exact h1.2
  -- the products of the coefficients of two cycles are constant
  have hcyc : ∀ c ∈ cycleGroup S (d + 1), ∀ c' ∈ cycleGroup S (d + 1), ∀ b ∈ F,
      c b * c' b = c a₀ * c' a₀ := by
    intro c hc c' hc'
    refine hind _ rfl fun a ha b hab h => ?_
    obtain ⟨s, hs, hf, h1, h2⟩ := hadj a ha b hab
    have h3 := hbd c hc.1 s hs a b hab.1 hf
    have h4 := hbd c' hc'.1 s hs a b hab.1 hf
    rw [show bd ℤ c = 0 from hc.2, Finsupp.coe_zero, Pi.zero_apply] at h3
    rw [show bd ℤ c' = 0 from hc'.2, Finsupp.coe_zero, Pi.zero_apply] at h4
    rw [← h]
    have h5 : c b = -(c a * bdFace ℤ a s * bdFace ℤ b s) := by
      linear_combination (-bdFace ℤ b s) * h3 - c b * h2
    have h6 : c' b = -(c' a * bdFace ℤ a s * bdFace ℤ b s) := by
      linear_combination (-bdFace ℤ b s) * h4 - c' b * h2
    rw [h5, h6]
    linear_combination (c a * c' a * (bdFace ℤ b s * bdFace ℤ b s)) * h1 + c a * c' a * h2
  -- a cycle with odd coefficients
  obtain ⟨z₀, hz₀, hodd⟩ : ∃ z₀ ∈ cycleGroup S (d + 1), ∀ t ∈ F, z₀ t % 2 = 1 := by
    let e : Finset α →₀ ℤ := ∑ t ∈ F, Finsupp.single t 1
    have heS : e ∈ Finsupp.supported ℤ ℤ (faces S (d + 1)) := Submodule.sum_mem _ fun t ht =>
      Finsupp.single_mem_supported ℤ _ (hFmem.1 ht)
    have he : ∀ t ∈ F, e t = 1 := fun t ht => by
      simp only [e, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [sum_ite_eq' F t fun _ => (1 : ℤ), ite_eq_left ht]
    have hsupp : SetChain.supp ℤ S d (bd ℤ e) := supp_bd ℤ (fun _ hs _ ht => hS ht hs) heS
    have heven : ∀ s, 2 ∣ bd ℤ e s := by
      intro s
      by_cases hs : bd ℤ e s = 0
      · rw [hs]
        exact dvd_zero 2
      have hsF : s ∈ facesFin S d := mem_facesFin.2 ((supp_iff ℤ).1 hsupp s hs)
      obtain ⟨a, b, hab, hf⟩ := hr s hsF
      have haf : a ∈ F.filter (s ⊆ ·) := by rw [hf]; exact mem_insert_self _ _
      have hbf : b ∈ F.filter (s ⊆ ·) := by rw [hf]; exact mem_insert_of_mem (mem_singleton_self _)
      obtain ⟨ha, hsa⟩ := mem_filter.1 haf
      obtain ⟨hb, hsb⟩ := mem_filter.1 hbf
      rw [hbd e heS s hsF a b hab hf, he a ha, he b hb, one_mul, one_mul]
      have h1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _
        (bdFace_mul_self hsa (by rw [(hFmem.1 ha).2, (mem_facesFin.1 hsF).2])))
      have h2 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _
        (bdFace_mul_self hsb (by rw [(hFmem.1 hb).2, (mem_facesFin.1 hsF).2])))
      omega
    let w : Finset α →₀ ℤ := (bd ℤ e).mapRange (· / 2) (by norm_num)
    have hw : (2 : ℤ) • w = bd ℤ e := by
      ext s
      change 2 * (bd ℤ e s / 2) = _
      exact Int.mul_ediv_cancel' (heven s)
    have hwS : SetChain.supp ℤ S d w := (supp_iff ℤ).2 fun s hs =>
      (supp_iff ℤ).1 hsupp s fun h => hs (by
      change bd ℤ e s / 2 = 0
      rw [h, Int.zero_ediv])
    have hw0 : bd ℤ w = 0 := by
      have h1 : (2 : ℤ) • bd ℤ w = 0 := by rw [← map_smul, hw, bd_bd]
      exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
    obtain ⟨y, hy, hyw⟩ := hH w hwS hw0
    refine ⟨e - (2 : ℤ) • y, ⟨Submodule.sub_mem _ heS (Submodule.smul_mem _ _ hy), ?_⟩,
      fun t ht => ?_⟩
    · change bd ℤ (e - (2 : ℤ) • y) = 0
      rw [map_sub, map_smul, hyw, hw, sub_self]
    · rw [Finsupp.sub_apply, he t ht, Finsupp.smul_apply, smul_eq_mul]
      omega
  -- the cycle with coefficients `1` and `-1`
  have hm0 : z₀ a₀ ≠ 0 := fun h => by
    have := hodd a₀ ha₀
    rw [h] at this
    omega
  have hz₀abs : ∀ t ∈ F, z₀ t = z₀ a₀ ∨ z₀ t = -z₀ a₀ := fun t ht =>
    mul_self_eq_mul_self_iff.1 (hcyc z₀ hz₀ z₀ hz₀ t ht)
  let z : Finset α →₀ ℤ := z₀.mapRange (· / z₀ a₀) (Int.zero_ediv _)
  have hzz : z₀ a₀ • z = z₀ := by
    ext t
    change z₀ a₀ * (z₀ t / z₀ a₀) = z₀ t
    refine Int.mul_ediv_cancel' ?_
    by_cases ht : t ∈ F
    · rcases hz₀abs t ht with h | h <;> rw [h]
      exact (dvd_neg).2 dvd_rfl
    · rw [show z₀ t = 0 from by_contra fun h => ht (hFmem.2 ((supp_iff ℤ).1 hz₀.1 t h))]
      exact dvd_zero _
  have hz : z ∈ cycleGroup S (d + 1) := by
    refine ⟨(supp_iff ℤ).2 fun t ht => (supp_iff ℤ).1 hz₀.1 t fun h => ht ?_, ?_⟩
    · change z₀ t / z₀ a₀ = 0
      rw [h, Int.zero_ediv]
    · have h1 : z₀ a₀ • bd ℤ z = 0 := by rw [← map_smul, hzz]; exact hz₀.2
      exact (smul_eq_zero.1 h1).resolve_left hm0
  have hz1 : ∀ t ∈ F, z t * z t = 1 := fun t ht => by
    rw [hcyc z hz z hz t ht]
    change z₀ a₀ / z₀ a₀ * (z₀ a₀ / z₀ a₀) = 1
    rw [Int.ediv_self hm0, one_mul]
  -- the pairing with `z`
  let φ : (Finset α →₀ ℤ) →ₗ[ℤ] ℤ := ∑ t ∈ F, z t • (Finsupp.lapply t : (Finset α →₀ ℤ) →ₗ[ℤ] ℤ)
  have hφ : ∀ c, φ c = ∑ t ∈ F, z t * c t := fun c => by
    simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
  have hφz : φ z = #F := by
    rw [hφ, sum_congr rfl hz1, sum_const, nsmul_eq_mul, mul_one]
  have hφδ : ∀ a, φ (coboundary S d a) = 0 := fun a => by
    rw [hφ]
    have h1 : ∀ t ∈ F, z t * coboundary S d a t = ∑ s, z t * bdFace ℤ t s * a s := fun t ht => by
      rw [coboundary_apply, ite_eq_left ht, mul_sum]
      exact sum_congr rfl fun s _ => by ring
    rw [sum_congr rfl h1, sum_comm]
    refine sum_eq_zero fun s _ => ?_
    rw [← sum_mul, ← bd_apply_eq_sum hz.1, show bd ℤ z = 0 from hz.2, Finsupp.coe_zero,
      Pi.zero_apply, zero_mul]
  let B : Submodule ℤ (Finset α →₀ ℤ) :=
    (Finsupp.supported ℤ ℤ (faces S d)).map (coboundary S d)
  -- modulo coboundaries all oriented facets are equal
  have hface : ∀ t ∈ F, z t • Finsupp.single t 1 - z a₀ • Finsupp.single a₀ 1 ∈ B := by
    refine hind _ (by rw [sub_self]; exact B.zero_mem) fun a ha b hab h => ?_
    obtain ⟨s, hs, hf, h1, h2⟩ := hadj a ha b hab
    have h3 := hbd z hz.1 s hs a b hab.1 hf
    rw [show bd ℤ z = 0 from hz.2, Finsupp.coe_zero, Pi.zero_apply] at h3
    have h4 : coboundary S d (Finsupp.single s 1) =
        bdFace ℤ a s • Finsupp.single a 1 + bdFace ℤ b s • Finsupp.single b 1 := by
      ext t
      rw [coboundary_apply, sum_eq_single s (fun s' _ h => by
        rw [Finsupp.single_apply, ite_eq_right h.symm, mul_zero]) (fun h => (h (mem_univ s)).elim),
        Finsupp.single_eq_same, mul_one, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hta : a = t
      · subst hta
        rw [ite_eq_left ha, ite_eq_left rfl, ite_eq_right hab.1.symm]
        ring
      by_cases htb : b = t
      · subst htb
        rw [ite_eq_left hab.2.1, ite_eq_left rfl, ite_eq_right hab.1]
        ring
      rw [ite_eq_right hta, ite_eq_right htb]
      split_ifs with ht
      · have h5 : bdFace ℤ t s = 0 := by_contra fun h' => by
          have : t ∈ F.filter (s ⊆ ·) := mem_filter.2 ⟨ht, subset_of_bdFace_ne_zero h'⟩
          rw [hf, mem_insert, mem_singleton] at this
          exact this.elim (fun h => hta h.symm) fun h => htb h.symm
        rw [h5]
        ring
      · ring
    have h5 : bdFace ℤ a s • Finsupp.single a 1 + bdFace ℤ b s • Finsupp.single b 1 ∈ B :=
      ⟨Finsupp.single s 1, Finsupp.single_mem_supported ℤ _ (mem_facesFin.1 hs), h4⟩
    have h6 := B.add_mem h (B.smul_mem (-(z a * bdFace ℤ a s)) h5)
    convert h6 using 1
    have h7 : -(z a * bdFace ℤ a s) * bdFace ℤ b s = z b := by
      linear_combination bdFace ℤ b s * h3 + z b * h2
    rw [smul_add, smul_smul, smul_smul, h7, show -(z a * bdFace ℤ a s) * bdFace ℤ a s = -z a by
      linear_combination (-z a) * h1, neg_smul]
    abel
  have hker : ∀ c ∈ Finsupp.supported ℤ ℤ (faces S (d + 1)), φ c = 0 → c ∈ B := by
    intro c hc h0
    have h1 : c = ∑ t ∈ F,
        (c t * z t) • (z t • Finsupp.single t 1 - z a₀ • Finsupp.single a₀ 1) := by
      simp_rw [smul_sub]
      rw [sum_sub_distrib, ← sum_smul, show ∑ t ∈ F, c t * z t = 0 by
        rw [← h0, hφ]; exact sum_congr rfl fun t _ => mul_comm _ _, zero_smul, sub_zero]
      ext t
      simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
        mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq' F t fun t => c t * z t * z t]
      split_ifs with ht
      · rw [mul_assoc, hz1 t ht, mul_one]
      · exact by_contra fun h => ht (hFmem.2 ((supp_iff ℤ).1 hc t h))
    rw [h1]
    exact B.sum_mem fun t ht => B.smul_mem _ (hface t ht)
  -- the two surjections from the chains on the facets
  let X := Finsupp.supported ℤ ℤ (faces S (d + 1))
  let f : X →+ ZMod #F :=
    (Int.castAddHom (ZMod #F)).comp (φ.toAddMonoidHom.comp X.subtype.toAddMonoidHom)
  have hf : ∀ c : X, f c = ((φ c : ℤ) : ZMod #F) := fun _ => rfl
  have hfs : Function.Surjective f := fun x => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    refine ⟨⟨(n * z a₀) • Finsupp.single a₀ 1,
      X.smul_mem _ (Finsupp.single_mem_supported ℤ _ (hFmem.1 ha₀))⟩, ?_⟩
    rw [hf, map_smul, hφ, sum_eq_single a₀ (fun t _ h => by
      rw [Finsupp.single_apply, ite_eq_right h.symm, mul_zero]) (fun h => (h ha₀).elim),
      Finsupp.single_eq_same, mul_one, smul_eq_mul, mul_assoc, hz1 a₀ ha₀, mul_one]
  have hbdX : ∀ c : X, bd ℤ (c : Finset α →₀ ℤ) ∈ cycleGroup S d := fun c =>
    ⟨supp_bd ℤ (fun _ hs _ ht => hS ht hs) c.2, bd_bd ℤ _⟩
  let g : X →ₗ[ℤ] criticalGroup S d := (Submodule.mkQ _).comp
    (((bd ℤ).comp X.subtype).codRestrict (cycleGroup S d) hbdX)
  have hg : ∀ c : X, g c = 0 ↔ bd ℤ (c : Finset α →₀ ℤ) ∈ laplacianImage S d := fun c =>
    Submodule.Quotient.mk_eq_zero _
  have hgs : Function.Surjective g := fun x => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨c, hc, hcy⟩ := hH y y.2.1 y.2.2
    refine ⟨⟨c, hc⟩, ?_⟩
    change Submodule.mkQ _ _ = _
    exact congrArg (Submodule.mkQ _) (Subtype.ext hcy)
  have hkereq : g.toAddMonoidHom.ker = f.ker := by
    ext c
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hf, ZMod.intCast_zmod_eq_zero_iff_dvd]
    change g c = 0 ↔ _
    rw [hg]
    constructor
    · rintro ⟨a, ha, hac⟩
      have h1 : (c : Finset α →₀ ℤ) - coboundary S d a ∈ cycleGroup S (d + 1) := by
        refine ⟨Submodule.sub_mem _ c.2 (coboundary_mem_supported a d), ?_⟩
        change bd ℤ _ = 0
        rw [map_sub, ← hac]
        exact sub_self _
      have h2 : φ c = φ ((c : Finset α →₀ ℤ) - coboundary S d a) := by rw [map_sub, hφδ, sub_zero]
      rw [h2, hφ, sum_congr rfl fun t ht => hcyc z hz _ h1 t ht, sum_const, nsmul_eq_mul]
      exact dvd_mul_right _ _
    · rintro ⟨n, hn⟩
      have h1 : φ ((c : Finset α →₀ ℤ) - n • z) = 0 := by
        rw [map_sub, map_smul, hφz, hn, smul_eq_mul]
        ring
      obtain ⟨a, ha, hac⟩ := hker _ (Submodule.sub_mem _ c.2 (Submodule.smul_mem _ n hz.1)) h1
      refine ⟨a, ha, ?_⟩
      change bd ℤ (coboundary S d a) = _
      rw [hac, map_sub, map_smul, show bd ℤ z = 0 from hz.2, smul_zero, sub_zero]
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective g.toAddMonoidHom hgs).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hkereq).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hfs))⟩

/-- **Critical groups of closed pseudomanifolds.** Let `K` be a closed pseudomanifold of dimension
`d` with `n` facets and without reduced integral homology in degree `d - 1`. Then the critical group
of `K` in dimension `d - 1` is cyclic of order `n`. -/
theorem nonempty_criticalGroup_equiv_zmod {K : PreAbstractSimplicialComplex α}
    (hr : ∀ s ∈ augFaces K, #s = d → (K.incidentFacets d s).encard = 2) (hK : K.IsPseudomanifold d)
    (hne : K ≠ ⊥) (hH : Acyc ℤ (augFaces K) d) :
    Nonempty (criticalGroup (augFaces K) d ≃+ ZMod {σ | σ ∈ K ∧ #σ = d + 1}.ncard) := by
  classical
  have hF : ∀ t, t ∈ facesFin (augFaces K) (d + 1) ↔ t ∈ K ∧ #t = d + 1 := fun t => by
    rw [mem_facesFin]
    refine and_congr_left fun hc => mem_augFaces_of_nonempty (card_pos.1 (by omega))
  have hn : {σ | σ ∈ K ∧ #σ = d + 1}.ncard = #(facesFin (augFaces K) (d + 1)) := by
    rw [← Set.ncard_coe_finset]
    exact congrArg _ (Set.ext fun t => (hF t).symm)
  rw [hn]
  refine nonempty_criticalGroup_equiv_zmod_of_faces (fun s t hts hs => ?_) (fun s hs => ?_)
    (fun a ha b hb => ?_) hH ?_
  · rcases t.eq_empty_or_nonempty with rfl | ht
    · exact empty_mem_augFaces
    rcases hs with rfl | hs
    · exact (ht.ne_empty (subset_empty.1 hts)).elim
    · exact .inr ((K.isRelLowerSet_faces hs).2 hts ht)
  · obtain ⟨hs1, hs2⟩ := mem_facesFin.1 hs
    obtain ⟨a, b, hab, h⟩ := Set.encard_eq_two.1 (hr s hs1 hs2)
    refine ⟨a, b, hab, Finset.ext fun t => ?_⟩
    have h1 : t ∈ K.incidentFacets d s ↔ t = a ∨ t = b := by rw [h]; rfl
    rw [mem_filter, hF, mem_insert, mem_singleton, ← h1, mem_incidentFacets_iff]
    tauto
  · have h1 := ((isPseudomanifold_def K d).1 hK).2 ⟨a, (hF a).1 ha⟩ ⟨b, (hF b).1 hb⟩
    refine Relation.ReflTransGen.lift Subtype.val (fun x y hxy => ?_) _ _ h1
    obtain ⟨h2, h3⟩ := (ridgeAdjacent_def _ _ _).1 hxy
    refine ⟨h2, (hF _).2 y.2, x.1 ∩ y.1, ?_, inter_subset_left, inter_subset_right⟩
    rw [← coe_inter, Set.ncard_coe_finset] at h3
    refine mem_facesFin.2 ⟨?_, h3⟩
    rcases (x.1 ∩ y.1).eq_empty_or_nonempty with h4 | h4
    · exact .inl h4
    · exact .inr ((K.isRelLowerSet_faces x.2.1).2 inter_subset_left h4)
  · obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
    obtain ⟨τ, hτ, -, hc⟩ := hK.isWeakPseudomanifold.isPure.exists_coface hσ
    exact ⟨τ, (hF τ).2 ⟨hτ, hc⟩⟩

/-- **Theorem 4.6 of arXiv:1101.3981** (A. M. Duval, C. J. Klivans and J. L. Martin). Let `K` be a
triangulation of the sphere of dimension `d` with `n` facets. Then the critical group of `K` in
dimension `d - 1` is isomorphic to `ℤ/n`. The triangulation need not be combinatorial. -/
theorem nonempty_criticalGroup_equiv_zmod_of_homeomorph_sphere
    {K : PreAbstractSimplicialComplex α}
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Nonempty (criticalGroup (augFaces K) d ≃+ ZMod {σ | σ ∈ K ∧ #σ = d + 1}.ncard) := by
  have hfin : K.faces.Finite := Set.toFinite _
  have hG := LocalHomology.isGorensteinStar_of_homeomorph_sphere (k := ℚ) e
  have hne := FaceNumbers.ne_bot_of_homeomorph_sphere e
  have hpure := FaceNumbers.isPure_of_homeomorph_sphere hfin e
  refine nonempty_criticalGroup_equiv_zmod (fun s hs hc => hG.encard_incidentFacets hs hc) ?_ hne ?_
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine (isPseudomanifold_def K 0).2 ⟨(isWeakPseudomanifold_def K 0).2
        ⟨hpure, fun ρ hρ => (not_isRidge_zero K ρ hρ).elim⟩, fun x y => ?_⟩
      by_cases hxy : x = y
      · rw [hxy]
      refine .single ((ridgeAdjacent_def _ _ _).2 ⟨fun h => hxy (Subtype.ext h), ?_⟩)
      obtain ⟨a, ha⟩ := card_eq_one.1 x.2.2
      obtain ⟨b, hb⟩ := card_eq_one.1 y.2.2
      have hab : a ≠ b := fun h => hxy (Subtype.ext (by rw [ha, hb, h]))
      rw [ha, hb, ← coe_inter, Set.ncard_coe_finset, card_eq_zero]
      exact disjoint_iff_inter_eq_empty.1 (disjoint_singleton.2 hab)
    · exact Rigidity.isPseudomanifold_of_isNormalPseudomanifold
        (Rigidity.isNormalPseudomanifold_of_homeomorph_sphere hd hfin e)
  · obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
    obtain ⟨τ, hτ, -, hc⟩ := hpure.exists_coface hσ
    have h1 := (FaceNumbers.isCohenMacaulay_of_homeomorph_sphere (R := ℤ) hfin e).isAcyclicBelow hτ
    exact isAcyclicBelow_iff.1 h1 d (by omega)

end TopComb.Laplacian
