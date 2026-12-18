module

public import TopComb.Index.OrientationCalculus

@[expose] public section

/-!
# Local degrees of equivariant maps with free zeros

Let a finite group `G` act on a connected oriented manifold `P` by homeomorphisms and on a real
vector space `V` of the same dimension by linear automorphisms, and let `F : P → V` be equivariant
with finitely many zeros, all of them free points. Then the local degree of `F` at `0` is
divisible by `|G|` (`TopComb.EquivHopf.card_dvd_localDegree`).

Each `g ∈ G` preserves or reverses the orientations of `P` and of `V`
(`TauCeti.HomologicalOrientation.eq_or_eq_neg`), so the local indices of `F` along an orbit are
`χ(g)` times each other for a sign `χ(g)` (`exists_localIndex_apply_eq`). If some `χ(g)` is `-1`,
the local degree, the sum of the local indices over the zeros, is its own negative. Otherwise the
local index is constant on the orbits, which have `|G|` elements each.

This is the counting step of the theorem of Kushkuley and Balanov (Theorem 5.3 of
arXiv:1502.02975, a generalized equivariant Hopf theorem).
-/

noncomputable section

open Set Topology Module TauCeti TauCeti.HomologicalOrientation

namespace TopComb.EquivHopf

variable {P E V : Type} [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} (o : HomologicalOrientation P E n) (oV : HomologicalOrientation V V n)
  (hE : finrank ℝ E = n) (hV : finrank ℝ V = n)

include hE hV in
/-- **Local indices along an orbit.** If `F ∘ T = L ∘ F` for a homeomorphism `T` of the connected
manifold `P` and a linear automorphism `L` of `V`, the local index of `F` at `T x` is a sign
`s = ±1`, independent of `x`, times the local index at `x`. -/
theorem exists_localIndex_apply_eq [ConnectedSpace P] (F : C(P, V)) (T : P ≃ₜ P) (L : V ≃L[ℝ] V)
    (hF : ∀ x, F (T x) = L (F x)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, o.localIndex oV F (T x) = s * o.localIndex oV F x := by
  have hT : IsOpenEmbedding T := T.isOpenEmbedding
  have hL : IsOpenEmbedding L := L.toHomeomorph.isOpenEmbedding
  have key : ∀ x, (o.comap hT).localIndex (oV.comap hL) F x = o.localIndex oV F (T x) :=
    fun x => localIndex_comap hV o oV hT hL (Filter.Eventually.of_forall fun z => hF z)
  rcases eq_or_eq_neg hE o (o.comap hT) with h1 | h1 <;>
    rcases eq_or_eq_neg hV oV (oV.comap hL) with h2 | h2
  · exact ⟨1, Or.inl rfl, fun x => by rw [← key x, h1, h2, one_mul]⟩
  · refine ⟨-1, Or.inr rfl, fun x => ?_⟩
    rw [← key x, h1, h2, localIndex_neg_right o oV hV, neg_one_mul]
  · refine ⟨-1, Or.inr rfl, fun x => ?_⟩
    rw [← key x, h1, h2, localIndex_neg_left o oV hV, neg_one_mul]
  · refine ⟨1, Or.inl rfl, fun x => ?_⟩
    rw [← key x, h1, h2, localIndex_neg_left o (-oV) hV, localIndex_neg_right o oV hV, neg_neg,
      one_mul]

variable {G : Type*} [Group G] [Fintype G]

include hE hV in
/-- **The local degree of an equivariant map with free zeros is divisible by `|G|`.** Let `G`
act on the connected manifold `P` by homeomorphisms `τ g` and on `V` by linear automorphisms
`σ g`, and let `F : P → V` satisfy `F (τ g x) = σ g (F x)`. If `F` has finitely many zeros and
`G` acts freely on them, then `|G|` divides the local degree of `F` at `0`. -/
theorem card_dvd_localDegree [ConnectedSpace P] (τ : G →* Equiv.Perm P)
    (hτ : ∀ g, Continuous (τ g)) (σ : G → V ≃L[ℝ] V) (F : C(P, V))
    (hF : ∀ g x, F (τ g x) = σ g (F x)) (hfin : (F ⁻¹' {0}).Finite)
    (hfree : ∀ x, F x = 0 → ∀ g, τ g x = x → g = 1) :
    (Fintype.card G : ℤ) ∣ o.localDegree oV hE F 0 := by
  classical
  let T : G → P ≃ₜ P := fun g =>
    { toEquiv := τ g
      continuous_toFun := hτ g
      continuous_invFun := by
        have : ⇑(τ g).symm = ⇑(τ g⁻¹) := by rw [map_inv]; rfl
        rw [Equiv.invFun_as_coe, this]; exact hτ g⁻¹ }
  have hT : ∀ g x, T g x = τ g x := fun _ _ => rfl
  choose s hs hsF using fun g => exists_localIndex_apply_eq o oV hE hV F (T g) (σ g) (hF g)
  set ι : P → ℤ := o.localIndex oV F
  set S := hfin.toFinset
  rw [localDegree_eq_sum_localIndex o oV hE hV F hfin]
  -- `τ g` permutes the zeros.
  have hzero : ∀ g x, F (τ g x) = 0 ↔ F x = 0 := fun g x => by
    rw [hF g x]; exact (σ g).map_eq_zero_iff
  have hperm : ∀ g, ∑ x ∈ S, ι (τ g x) = ∑ x ∈ S, ι x := fun g => by
    refine Finset.sum_nbij' (τ g) (τ g).symm (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => by simp) (fun x _ => by simp) (fun x _ => rfl)
    · simp only [S, Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hx ⊢
      exact (hzero g x).2 hx
    · simp only [S, Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hx ⊢
      rw [← hzero g, Equiv.apply_symm_apply]; exact hx
  by_cases hneg : ∃ g, s g = -1
  · -- The sum is its own negative.
    obtain ⟨g, hg⟩ := hneg
    have h := hperm g
    simp only [ι, ← hT g, hsF g, hg, neg_one_mul, Finset.sum_neg_distrib] at h
    have : ∑ x ∈ S, ι x = 0 := by linarith
    rw [this]; exact dvd_zero _
  · -- The local index is constant on orbits, which have `|G|` elements.
    have hs1 : ∀ g, s g = 1 := fun g => (hs g).resolve_right fun h => hneg ⟨g, h⟩
    have hconst : ∀ g x, ι (τ g x) = ι x := fun g x => by
      have := hsF g x; rw [hs1 g, one_mul] at this; exact this
    let _ : MulAction G P := MulAction.compHom P τ
    have hsmul : ∀ (g : G) (x : P), g • x = τ g x := fun _ _ => rfl
    let q : P → Quotient (MulAction.orbitRel G P) := Quotient.mk _
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image q) (g := q)
      (fun x hx => Finset.mem_image_of_mem q hx)]
    refine Finset.dvd_sum fun c hc => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hc
    have hx₀' : F x₀ = 0 := by simpa [S] using hx₀
    -- The fibre of `q` in `S` over the orbit of `x₀` is the orbit, with `|G|` elements.
    have hfib : S.filter (fun x => q x = q x₀) = Finset.univ.image fun g : G => τ g x₀ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, S,
        Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨-, hq⟩
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hq))
        exact ⟨g, by rw [← hsmul]; exact hg⟩
      · rintro ⟨g, rfl⟩
        refine ⟨(hzero g x₀).2 hx₀', ?_⟩
        exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit x₀ g))
    have hinj : Function.Injective fun g : G => τ g x₀ := fun g h hgh => by
      have h1 : τ (h⁻¹ * g) x₀ = x₀ := by
        simp only at hgh
        rw [map_mul, Equiv.Perm.mul_apply, hgh, ← Equiv.Perm.mul_apply, ← map_mul,
          inv_mul_cancel, map_one, Equiv.Perm.one_apply]
      have := hfree x₀ hx₀' _ h1
      rw [inv_mul_eq_one] at this; exact this.symm
    rw [hfib, Finset.sum_image fun g _ h _ hgh => hinj hgh,
      Finset.sum_congr rfl fun g _ => hconst g x₀, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact dvd_mul_right _ _

end TopComb.EquivHopf
