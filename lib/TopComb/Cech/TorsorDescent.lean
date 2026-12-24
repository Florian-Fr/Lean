module

public import TopComb.Cech.TorsorMonodromy
public import TopComb.Cech.DoubleCoverTrivial

@[expose] public section

/-!
# Descent of principal bundles along maps with connected fibres

Let `π : X → Y` be an open surjection with connected fibres, for example the orbit map of an action
of a connected group.

* `TopComb.Cech.IsTorsorData.exists_descent`: a principal bundle over `X` with a discrete abelian
  group which has sections over the preimages of small open sets of `S ⊆ Y` is over `π⁻¹(S)` the
  pull-back of a principal bundle over `S`.
-/

noncomputable section

open Set Filter Topology Function

namespace TopComb.Cech

variable {A X Y : Type*} [AddCommGroup A] [TopologicalSpace X] [TopologicalSpace Y]

/-- **Descent of principal bundles.** Let `π : X → Y` be an open surjective map with connected
fibres and let `t` be a principal bundle over `X` with the discrete abelian group `A`. If every
point of `S ⊆ Y` has a neighbourhood `N` such that `t` has a section over `π⁻¹(N)`, then there are a
principal bundle `t'` over `S` and an isomorphism `θ` from the pull-back of `t'` to `t` over
`π⁻¹(S)`: it takes sections of `t'` along `π ∘ f` to sections of `t` along `f`. -/
theorem exists_descent {π : X → Y} (hπ : Continuous π) (hπo : IsOpenMap π)
    (hπs : Surjective π) (hc : ∀ y, IsPreconnected (π ⁻¹' {y})) {t : X → X → A} {S : Set Y}
    (h : ∀ y ∈ S, ∃ N ∈ 𝓝 y, ∃ m, IsTorsorSection (π ⁻¹' N) t m) :
    ∃ (t' : Y → Y → A) (θ : X → A), IsTorsorData S t' ∧
      ∀ {Z : Type*} [TopologicalSpace Z] {f : Z → X}, Continuous f → ∀ {T : Set Z},
        (∀ z ∈ T, π (f z) ∈ S) → ∀ {n : Z → A},
          IsTorsorSection T (fun z z' => t' (π (f z)) (π (f z'))) n →
            IsTorsorSection T (fun z z' => t (f z) (f z')) fun z => θ (f z) + n z := by
  classical
  let S' : Set Y := {y | ∃ N ∈ 𝓝 y, ∃ m, IsTorsorSection (π ⁻¹' N) t m}
  have h' : ∀ y, ∃ (N : Set Y) (m : X → A), y ∈ S' → IsOpen N ∧ y ∈ N ∧
      IsTorsorSection (π ⁻¹' N) t m := fun y => by
    by_cases hy : y ∈ S'
    · obtain ⟨N, hN, m, hm⟩ := hy
      obtain ⟨N', hN', hNo, hyN⟩ := mem_nhds_iff.1 hN
      exact ⟨N', m, fun _ => ⟨hNo, hyN, fun x hx => hm x (hN' hx)⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hy⟩
  choose N m hN using h'
  choose r hr using hπs
  -- the difference of two sections is constant on the fibres
  have key : ∀ y ∈ S', ∀ y' ∈ S', ∀ {x x' : X}, π x = π x' → π x ∈ N y → π x ∈ N y' →
      m y x - m y' x = m y x' - m y' x' := fun y hy y' hy' {x x'} hx h1 h2 => by
    refine eq_of_eventually_eq (f := fun x => m y x - m y' x) (hc (π x')) (fun z hz => ?_)
      (mem_singleton _) hx
    have hz' : π z = π x := hz.trans hx.symm
    exact mem_nhdsWithin_of_mem_nhds (((hN y hy).2.2).eventually_sub_eq (hN y' hy').2.2
      (show π z ∈ N y from hz' ▸ h1) (show π z ∈ N y' from hz' ▸ h2))
  have hev : ∀ y ∈ S', ∀ y' ∈ S', ∀ z ∈ N y, z ∈ N y' →
      ∀ᶠ w in 𝓝 z, m y (r w) - m y' (r w) = m y (r z) - m y' (r z) := fun y hy y' hy' z h1 h2 => by
    have h3 := ((hN y hy).2.2).eventually_sub_eq (hN y' hy').2.2 (x := r z)
      (show π (r z) ∈ N y from (hr z).symm ▸ h1) (show π (r z) ∈ N y' from (hr z).symm ▸ h2)
    have h4 := (hπo.image_mem_nhds h3)
    rw [hr] at h4
    filter_upwards [h4, (hN y hy).1.mem_nhds h1, (hN y' hy').1.mem_nhds h2] with w hw hw1 hw2
    obtain ⟨x, hx, rfl⟩ := hw
    exact (key y hy y' hy' (hr _) ((hr _).symm ▸ hw1) ((hr _).symm ▸ hw2)).trans hx
  refine ⟨fun y y' => -m y (r y'), fun x => m (π x) x - m (π x) (r (π x)), fun y hy => ?_,
    fun {Z _ f} hf {T} hT {n} hn z hz => ?_⟩
  · replace hy : y ∈ S' := h y hy
    filter_upwards [(hN y hy).1.mem_nhds (hN y hy).2.1] with y' hy'
    have h1 : y' ∈ S' := ⟨N y, (hN y hy).1.mem_nhds hy', m y, (hN y hy).2.2⟩
    filter_upwards [hev y hy y' h1 y' hy' (hN y' h1).2.1] with z hz
    rw [neg_sub_neg, neg_sub_neg, ← neg_sub, hz, neg_sub]
  · have hy : π (f z) ∈ S' := h _ (hT z hz)
    have h1 : ∀ᶠ z' in 𝓝 z, π (f z') ∈ N (π (f z)) :=
      (hπ.comp hf).continuousAt.eventually_mem ((hN _ hy).1.mem_nhds (hN _ hy).2.1)
    filter_upwards [h1, hn z hz, hf.continuousAt.eventually ((hN _ hy).2.2 (f z) (hN _ hy).2.1)]
      with z' hz' h2 h3
    have h4 : π (f z') ∈ S' := ⟨N _, (hN _ hy).1.mem_nhds hz', m _, (hN _ hy).2.2⟩
    have h5 := key _ hy _ h4 (hr (π (f z'))).symm hz' (hN _ h4).2.1
    linear_combination (norm := module) h2 + h3 - h5

end TopComb.Cech
