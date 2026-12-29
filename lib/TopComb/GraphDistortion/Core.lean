module

public import TopComb.GraphDistortion.Pullback

/-! # Density on the core at the shortest-edge scale -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

open Filter Topology

variable {X E : Type*} [MetricSpace X] {f : X → X} {A B : Charge X} {r δ : ℝ}

theorem Core.nontrivial (G : Core X E) {i : E} {t : ℝ} (ht : t ∈ Ioo 0 (G.w i).len)
    (hp : G.run i t ∈ noncut X) (hu : ∀ y, (G.w i).atPt y = t → y = G.run i t) :
    ¬ ExactOn univ (G.w i).wrap := by
  rintro ⟨b,hb⟩
  let w := G.w i
  let p := G.run i t
  let d := fun x => b x - w.mark t x
  have he {x y} (hx : x ≠ p) (hy : y ≠ p) : d x = d y := by
    have hc : IsPreconnected ({p}ᶜ : Set X) := hp
    refine hc.induction₂ (fun u v => d u = d v) ?_
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx hy
    intro u hu'
    have hh : w.atPt u ≠ t := fun h => hu' (hu u h)
    apply mem_nhdsWithin_of_mem_nhds
    filter_upwards [hb u trivial,w.marked_near ht hh] with v hv hv'
    dsimp [d]
    rw [sub_eq_iff_eq_add.mp ((hv trivial).symm.trans hv')]
    abel
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (hb p trivial)
  have hw := w.pos
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min (lt_min hε (show 0 < w.len/2 by positivity))
    (lt_min ht.1 (sub_pos.mpr ht.2)))
  obtain ⟨⟨he',hl⟩,h₁,h₂⟩ : (a < ε ∧ a < w.len/2) ∧ a < t ∧ a < w.len - t :=
    by simpa only [lt_min_iff] using ha'
  have hb' (s) (hs : s ∈ Ioo 0 (G.w i).len) (hd : |s-t| = a) :
      b (G.run i s) = b p := by
    have hd' : dist (G.run i s) p < ε :=
      (G.edge i s ⟨hs.1.le,hs.2.le⟩ t ⟨ht.1.le,ht.2.le⟩).trans_lt
        (by rwa [Real.dist_eq,hd])
    have hh := h hd' trivial
    unfold Winding.wrap at hh
    change (if (G.w i).len/2 < |(G.w i).atPt (G.run i t) - (G.w i).atPt (G.run i s)|
      then (1 : ZMod 2) else 0) = _ at hh
    rw [G.read ht,G.read hs,abs_sub_comm,hd,ite_eq_right hl.not_gt] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  have hL : t-a ∈ Ioo 0 (G.w i).len := ⟨by linarith,by linarith [ht.2]⟩
  have hR : t+a ∈ Ioo 0 (G.w i).len := ⟨by linarith [ht.1],by change t+a < w.len; linarith⟩
  have ne (s) (hs : s ∈ Ioo 0 (G.w i).len) (hn : s ≠ t) : G.run i s ≠ p := by
    intro e
    exact hn ((G.read hs).symm.trans ((congrArg (G.w i).atPt e).trans (G.read ht)))
  have hv := he (ne _ hL (by linarith)) (ne _ hR (by linarith))
  have h₃ : |t-a-t| = a := by rw [show t-a-t = -a by ring,abs_neg,abs_of_pos ha]
  have h₄ : |t+a-t| = a := by rw [show t+a-t = a by ring,abs_of_pos ha]
  dsimp [d,w,Winding.mark] at hv
  rw [hb' _ hL h₃,hb' _ hR h₄,G.read hL,G.read hR,ite_eq_right (by linarith : ¬ t < t-a),
    ite_eq_left (by linarith : t < t+a)] at hv
  rw [sub_zero,eq_sub_iff_add_eq,add_eq_left] at hv
  exact one_ne_zero hv

variable [IsGeodesicSpace X]

theorem Approx.missing (hf : Approx f δ) (hδ : δ < 2*r)
    {S : Set X} {w : Winding X} {t : ℝ} {p : X} (ht : t ∈ Ioo 0 w.len)
    (hu : ∀ y, w.atPt y = t → y = p) (hl : 2*r ≤ w.len/3)
    (hm : p ∉ tube (f '' S) r) :
    ExactOn S (pull f w.wrap) := by
  have far (x) (hx : x ∈ S) : r ≤ dist p (f x) :=
    le_of_not_gt fun h => hm ⟨_,mem_image_of_mem f hx,h⟩
  refine ⟨w.mark t ∘ f,fun x hx => ?_⟩
  filter_upwards [hf.near hδ x] with y hy hy'
  have hh : ∀ z, dist (f x) z + dist z (f y) = dist (f x) (f y) → z ∈ ({p}ᶜ : Set X) := by
    rintro z hz (h : z = p)
    subst z
    linarith [far x hx,far y hy',hy.1,dist_comm (f x) p]
  exact ExactOn.segment (w.cocycle (U := ({p}ᶜ : Set X)) hl)
    (b := w.mark t) (fun z hz => (w.marked_near ht (fun h => hz (hu z h))).mono
      (fun _ h _ => h)) hy.1 hh

variable [Fintype E]

theorem Approx.regular (hf : Approx f δ) (hδ : δ < 2*r) (hr : 0 < r)
    (G : Core X E) (hg : G.Spans) (hw : ∀ i, 8*r ≤ (G.w i).len/3) :
    G.regular ⊆ tube (f '' G.base) r := by
  rintro _ ⟨hp,i,t,ht,rfl,hu⟩
  by_contra hm
  obtain ⟨v,hv⟩ := G.unit i
  have h0 : G.form 0 = 0 := by ext; simp [Core.form]
  have he : ExactOn G.base (pull f (G.form v)) := by
    rw [hv]
    exact hf.missing hδ ht hu (by linarith [hw i]) hm
  have ht' := Grown.extend (U := univ) hg (hf.cocycle hδ hr (G.form_cocycle v hw))
    (by positivity) (by simpa using he)
  rw [inter_univ] at ht'
  have ee : charges (pull f (G.form v)) = charges (pull f (G.form 0)) := by
    rw [charges_eq,h0,show pull f (0 : Charge X) = 0 by rfl,sub_zero]
    exact ht'
  have hh := hf.injects hδ hr G hg hw v 0 ee
  rw [charges_eq,h0,sub_zero,hv] at hh
  exact G.nontrivial ht hp hu hh

/-- At every non-leaf non-cut point, the image of the core comes within r. -/
theorem Approx.core (hf : Approx f δ) (hδ : δ < 2*r) (hr : 0 < r)
    (G : Core X E) (hg : G.Spans) (hw : ENNReal.ofReal r < G.shortest / 24) :
    ∀ x ∈ noncut X, x ∉ G.leaves → x ∈ tube (f '' G.base) r := by
  rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num),← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul hr.le] at hw
  have hh (i) : 8*r ≤ (G.w i).len/3 := by
    have hi := hw.trans_le (iInf_le (fun i => ENNReal.ofReal (G.w i).len) i)
    rw [ENNReal.ofReal_lt_ofReal_iff (G.w i).pos] at hi
    linarith
  intro x hx hn
  have hc : x ∈ closure G.regular := by by_contra ho; exact hn ⟨hx,ho⟩
  obtain ⟨u,hu,hu'⟩ := exists_between (show max 0 (δ/2) < r by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp hc (r-u) (by linarith)
  obtain ⟨z,hz,hz'⟩ := hf.regular (r := u) (by linarith [(max_lt_iff.mp hu).2])
    (max_lt_iff.mp hu).1 G hg (fun i => by linarith [hh i]) hy
  exact ⟨z,hz,by linarith [dist_triangle x y z]⟩

end TopComb.GraphDistortion
