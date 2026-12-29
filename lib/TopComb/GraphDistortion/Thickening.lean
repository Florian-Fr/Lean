module

public import TopComb.GraphDistortion.Basic
public import TopComb.GromovHyperbolic.Segments

/-! # Connected thickenings of approximate images -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic

variable {X : Type*} [MetricSpace X] {A S : Set X} {r δ : ℝ} {x y z : X}

/-- Open metric thickening. -/
def tube (A : Set X) (r : ℝ) := {x | ∃ y ∈ A, dist x y < r}

theorem into_tube (hr : 0 < r) (hx : x ∈ A) : x ∈ tube A r :=
  ⟨x,hx,by rwa [dist_self]⟩

theorem comp_eq (h : IsPreconnected A) (hs : A ⊆ S) (hx : x ∈ A) (hy : y ∈ A) :
    connectedComponentIn S x = connectedComponentIn S y :=
  connectedComponentIn_eq (h.subset_connectedComponentIn hx hs hy)

theorem pre_of_eq (h : ∀ x ∈ S, ∀ y ∈ S,
    connectedComponentIn S x = connectedComponentIn S y) : IsPreconnected S :=
  isPreconnected_of_forall_pair fun x hx y hy =>
    ⟨_,connectedComponentIn_subset S x,mem_connectedComponentIn hx,
      by rw [h x hx y hy]; exact mem_connectedComponentIn hy,isPreconnected_connectedComponentIn⟩

variable [IsGeodesicSpace X]

theorem connected_all : IsPreconnected (univ : Set X) := by
  refine isPreconnected_of_forall_pair fun a _ b _ => ?_
  obtain ⟨T,ht⟩ := exists_isSegment a b
  exact ⟨T,subset_univ _,ht.left_mem,ht.right_mem,ht.isPreconnected⟩

theorem into_comp (ha : y ∈ A) (h : dist x y < r) :
    connectedComponentIn (tube A r) x = connectedComponentIn (tube A r) y := by
  obtain ⟨T,ht⟩ := exists_isSegment x y
  refine comp_eq ht.isPreconnected (fun p hp => ⟨y,ha,?_⟩) ht.left_mem ht.right_mem
  linarith [ht.dist_add_dist hp,dist_nonneg (x := x) (y := p)]

theorem meet_balls (hx : x ∈ A) (hy : y ∈ A) (h : dist x y < 2*r) :
    connectedComponentIn (tube A r) x = connectedComponentIn (tube A r) y := by
  obtain ⟨T,ht⟩ := exists_isSegment x y
  obtain ⟨p,_,hp,hp'⟩ := ht.exists_dist_eq (r := dist x y/2)
    (by positivity) (by linarith [dist_nonneg (x := x) (y := y)])
  exact (into_comp (x := p) hx (by rw [dist_comm]; linarith)).symm.trans
    (into_comp hy (by linarith))

theorem tube_connected (hs : IsPreconnected S) (hδ : δ < 2*r) (f : X → X)
    (hf : ∀ x ∈ S, f x ∈ A)
    (hl : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ dist x y + δ)
    (hd : ∀ a ∈ A, ∃ x ∈ S, dist a (f x) ≤ δ) :
    IsPreconnected (tube A r) := by
  let C := connectedComponentIn (tube A r)
  have eq {x y} (hx : x ∈ S) (hy : y ∈ S) : C (f x) = C (f y) := by
    refine hs.induction₂ (fun u v => C (f u) = C (f v)) ?_
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx hy
    intro u hu
    refine mem_nhdsWithin_iff.mpr ⟨2*r-δ,by linarith,?_⟩
    rintro v ⟨hv,hv'⟩
    apply meet_balls (hf _ hu) (hf _ hv')
    rw [mem_ball,dist_comm] at hv
    linarith [hl u hu v hv']
  have near (z) (hz : z ∈ tube A r) : ∃ x ∈ S, C z = C (f x) := by
    obtain ⟨a,ha,hz'⟩ := hz
    obtain ⟨x,hx,h⟩ := hd a ha
    exact ⟨x,hx,(into_comp ha hz').trans (meet_balls ha (hf _ hx) (h.trans_lt hδ))⟩
  refine pre_of_eq fun x hx y hy => ?_
  obtain ⟨u,hu,hx'⟩ := near x hx
  obtain ⟨v,hv,hy'⟩ := near y hy
  exact hx'.trans ((eq hu hv).trans hy'.symm)

theorem Match.connected (R : Match A δ) (hδ : δ < 2*r) : IsPreconnected (tube A r) := by
  choose f hf using R.left
  refine tube_connected connected_all hδ f (fun x _ => R.mem (hf x))
    (fun x _ y _ => by linarith [(abs_le.mp (R.bound (hf x) (hf y))).1]) ?_
  intro a ha
  obtain ⟨x,hx⟩ := R.right a ha
  exact ⟨x,mem_univ _,by linarith [(abs_le.mp (R.bound hx (hf x))).1,dist_self x]⟩

theorem Approx.connected {f : X → X} (hf : Approx f δ) (hδ : δ < 2*r)
    (hs : IsPreconnected S) : IsPreconnected (tube (f '' S) r) := by
  refine tube_connected hs hδ f (fun _ hx => mem_image_of_mem _ hx)
    (fun x _ y _ => by linarith [(abs_le.mp (hf x y)).1]) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx,by rw [dist_self]; exact (abs_nonneg _).trans (hf x x)⟩

end TopComb.GraphDistortion
