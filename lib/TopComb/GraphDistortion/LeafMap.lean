module

public import TopComb.GraphDistortion.LeafEdges

/-! # Extending the images of leaves and removing the loss at the endpoints -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

variable {X : Type*} [MetricSpace X] [IsGeodesicSpace X] [CompactSpace X]
    {f : X → X} {L K : Set X} {r δ t : ℝ}

/-- The image of a terminal endpoint separates a leaf from the image of
the entire graph beyond its terminal interval. -/
theorem Approx.endpoint (hf : Approx f δ) (hδ : δ < 2*r) (hr : 0 < r)
    (h : Terminal L K t) (ht : 4*r < t)
    (hk : ∀ x ∈ noncut X, x ∉ L → x ∈ tube (f '' K) r) (a : L) :
    ∃ v : L, ∀ q, t ≤ dist a.val q →
      v.val ∉ side (f a.val) (f q) ∧
      dist v.val (f q) = dist v.val (f a.val) + dist (f a.val) (f q) := by
  let D := {y | t ≤ dist a.val y}
  let U := tube (f '' D) r
  have sub (q) (hq : q ∈ D) : f q ∈ U := into_tube hr (mem_image_of_mem _ hq)
  have hc : IsPreconnected U := hf.connected hδ (h.connected a.property)
  have hm : f a.val ∉ U := by
    rintro ⟨_,⟨q,hq,rfl⟩,hd⟩
    change t ≤ dist a.val q at hq
    linarith [(abs_le.mp (hf a.val q)).2]
  obtain ⟨p,hp⟩ := h.endpt _ a.property
  have hu := sub p hp.ge
  obtain ⟨v,hv,hn,he⟩ := behind hc hu hm
  have ht' : U ⊆ ({f a.val}ᶜ : Set X) := fun y hy ey =>
    hm ((show y = f a.val from ey) ▸ hy)
  have hl : v ∈ L := by
    by_contra h'
    obtain ⟨_,⟨z,hz,rfl⟩,hd⟩ := hk v hv h'
    exact hn (hc.subset_connectedComponentIn hu ht'
      ⟨_,mem_image_of_mem f (show z ∈ D from h.core _ a.property z hz),hd⟩)
  refine ⟨⟨v,hl⟩,fun q hq => ⟨?_,he _ (sub q hq)⟩⟩
  rw [side,← comp_eq hc ht' hu (sub q hq)]
  exact hn

theorem Approx.leaves_close (hf : Approx f δ) (hδ : δ < 2*r) (hr : 0 < r)
    (h : Terminal L K t) (ht : 4*r < t) (hs : ENNReal.ofReal (2*r) < separation L)
    (hk : ∀ x ∈ noncut X, x ∉ L → x ∈ tube (f '' K) r) : L ⊆ tube (f '' univ) (2*r) := by
  classical
  choose g he using hf.endpoint hδ hr h ht hk
  let := (h.finite (by linarith)).fintype
  have hpos (a b : L) (hne : a ≠ b) : t ≤ dist a.val b.val :=
    h.other _ a.property _ b.property (fun e => hne (Subtype.ext e))
  have eq (a b : L) (hne : a ≠ b) :
      dist (g a) (g b) = dist (g a).val (f a.val) + dist (f a.val) (f b.val) +
        dist (g b).val (f b.val) := by
    have hab := hpos a b hne
    have hp : 0 < dist (f a.val) (f b.val) := by linarith [(abs_le.mp (hf a.val b.val)).2]
    have eb := (he b a.val (hpos b a (Ne.symm hne))).2
    have hh : (g b).val ∈ side (f a.val) (f b.val) := by
      by_contra hn
      have hv := via hn (side_self (dist_pos.mp hp).symm)
      linarith [dist_comm (f b.val) (f a.val)]
    rw [Subtype.dist_eq,via (he a b.val hab).1 hh,dist_comm (f a.val),eb,
      dist_comm (f b.val) (f a.val)]
    ring
  have inj : Function.Injective g := by
    intro a b e
    by_contra hn
    have heq := eq a b hn
    rw [e,dist_self] at heq
    linarith [hpos a b hn,(abs_le.mp (hf a.val b.val)).2,
      dist_nonneg (x := (g b).val) (y := f b.val),dist_nonneg (x := (g b).val) (y := f a.val)]
  have hle (a b : L) : dist a b ≤ dist (g a) (g b) + 2*r := by
    by_cases hn : a = b
    · rw [hn,dist_self,dist_self]; linarith
    rw [eq a b hn,Subtype.dist_eq]
    linarith [(abs_le.mp (hf a.val b.val)).2,
      dist_nonneg (x := (g b).val) (y := f b.val),dist_nonneg (x := (g a).val) (y := f a.val)]
  intro v hv
  obtain ⟨a,ha⟩ := Finite.injective_iff_surjective.mp inj ⟨v,hv⟩
  refine ⟨_,mem_image_of_mem f (mem_univ a.val),?_⟩
  by_cases hex : ∃ b, a ≠ b
  · obtain ⟨b,hb⟩ := hex
    have hh := permutation g inj hs hle a b
    rw [eq a b hb,Subtype.dist_eq,ha] at hh
    change dist a.val b.val = dist v (f a.val) + dist (f a.val) (f b.val) +
      dist (g b).val (f b.val) at hh
    linarith [(abs_le.mp (hf a.val b.val)).2,dist_nonneg (x := (g b).val) (y := f b.val)]
  -- With a single leaf the farthest-point distance replaces a pairwise distance.
  have hga : g a = a := (not_ne_iff.mp (fun hn => hex ⟨g a,hn⟩)).symm
  have hv' : v = a.val := congrArg Subtype.val (ha.symm.trans hga)
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set X).Nonempty from ⟨v,trivial⟩)
    ((continuous_const (y := a.val)).dist continuous_id).continuousOn
  have far (x) : dist a.val x ≤ dist a.val z := hz (mem_univ x)
  obtain ⟨p,hp⟩ := h.endpt _ a.property
  have hh := (he a z (hp.ge.trans (far p))).2
  rw [hga] at hh
  rw [hv']
  linarith [far (f z),(abs_le.mp (hf a.val z)).2]

theorem Approx.fractional [Nonempty X] (hf : Approx f δ) (hδ : δ < 2*r) (hr : 0 < r)
    (h : Terminal L K t) (ht : 4*r < t) (hs : ENNReal.ofReal (2*r) < separation L)
    (hk : ∀ x ∈ noncut X, x ∉ L → x ∈ tube (f '' K) r) :
    tube (f '' univ) (2*r) = univ := by
  have hr' : 0 < 2*r := by positivity
  refine fills (hf.connected (by linarith) connected_all)
    ⟨_,into_tube hr' (mem_image_of_mem f (mem_univ (Classical.arbitrary X)))⟩ ?_
  intro x hx
  by_cases hm : x ∈ L
  · exact hf.leaves_close hδ hr h ht hs hk hm
  obtain ⟨_,⟨z,_,rfl⟩,hd⟩ := hk x hx hm
  exact ⟨_,mem_image_of_mem f (mem_univ z),by linarith⟩

end TopComb.GraphDistortion
