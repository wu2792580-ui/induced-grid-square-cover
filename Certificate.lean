import SquareCover

namespace SquareCover
deriving instance DecidableEq for Edge

def boundaryList (a : Point) : List Edge :=
  let (x,y) := a
  [.h x y,.h (x+1) y,.h x (y+2),.h (x+1) (y+2),
   .v x y,.v (x+2) y,.v x (y+1),.v (x+2) (y+1)]

theorem mem_boundaryList (a : Point) (e : Edge) :
    e ∈ boundaryList a ↔ integerBoxEdge a e := by
  obtain ⟨x,y⟩ := a
  cases e <;> simp [boundaryList,integerBoxEdge] <;> omega

def edgeOrigin : Edge → Point
  | .h x y | .v x y => (x,y)

def decodeIndex (E : List Edge) (i : Fin E.length) := edgeOrigin E[i.val]

def checkCertificate (E : List Edge) (K : Nat) (I : List (Fin E.length)) : Bool :=
  let A := I.map (decodeIndex E)
  let edges := A.flatMap boundaryList
  decide (A.Nodup ∧ A.length = K) &&
    E.all (fun e => edges.contains e) && edges.all (fun e => E.contains e)

private theorem liftList {α β : Type} (f : α → β) (L : List β)
    (h : ∀ a ∈ L, ∃ i, f i = a) : ∃ I : List α, I.map f = L := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons a L ih =>
    obtain ⟨i,hi⟩ := h a (by simp)
    obtain ⟨I,hI⟩ := ih (fun b hb => h b (by simp [hb]))
    exact ⟨i::I,by simp [hi,hI]⟩

private theorem uniqueLen (L : List Point) : (uniquePoints L).length ≤ L.length := by
  induction L with
  | nil => simp [uniquePoints]
  | cons a L ih =>
    simp only [uniquePoints,List.length_cons]
    split
    · omega
    · exact Nat.succ_le_succ ih

theorem checkCertificate_spec (E : List Edge) (K : Nat) (I : List (Fin E.length)) :
    checkCertificate E K I = true ↔
    (I.map (decodeIndex E)).Nodup ∧ I.length=K ∧
    ∀ e, e∈E ↔ ∃ a ∈ I.map (decodeIndex E), integerBoxEdge a e := by
  simp only [checkCertificate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,List.length_map,List.mem_flatMap,mem_boundaryList]
  constructor
  · rintro ⟨⟨⟨hn,hl⟩,hf⟩,hb⟩
    exact ⟨hn,hl,fun e => ⟨hf e,hb e⟩⟩
  · rintro ⟨hn,hl,he⟩
    exact ⟨⟨⟨hn,hl⟩,fun e => (he e).1⟩,fun e => (he e).2⟩

theorem bounded_certificate_iff (E : List Edge) (K : Nat) :
    IntegerSquareCover (fun e => e∈E) K ↔
    ∃ I : List (Fin E.length), I.length ≤ E.length ∧ checkCertificate E K I = true := by
  constructor
  · rintro ⟨A,hn,hl,he⟩
    have origin (a : Point) (ha : a∈A) : ∃ i, decodeIndex E i = a := by
      have hm := (he (.h a.1 a.2)).2 ⟨a,ha,by simp [integerBoxEdge]⟩
      obtain ⟨i,h,hi⟩ := List.mem_iff_getElem.mp hm
      exact ⟨⟨i,h⟩,by simp [decodeIndex,hi,edgeOrigin]⟩
    obtain ⟨I,hI⟩ := liftList _ A origin
    have hlen : I.length=A.length := by simpa using congrArg List.length hI
    have sub : A ⊆ uniquePoints (E.map edgeOrigin) := by
      intro a ha
      obtain ⟨i,hi⟩ := origin a ha
      exact ((unique_points_spec _).2 _).2 (List.mem_map.mpr ⟨_,List.getElem_mem i.isLt,hi⟩)
    have hcap := length_le_of_subset hn sub (unique_points_spec _).1
    have hsize := uniqueLen (E.map edgeOrigin)
    simp only [List.length_map] at hsize
    exact ⟨I,by omega,(checkCertificate_spec ..).2 (by rw [hI,hlen]; exact ⟨hn,hl,he⟩)⟩
  · rintro ⟨I,_,hi⟩
    obtain ⟨hn,hl,he⟩ := (checkCertificate_spec ..).1 hi
    exact ⟨_,hn,by simpa using hl,he⟩

private theorem flatBound {α β : Type} (f : α → List β) (L : List α) (c : Nat)
    (h : ∀ x, (f x).length ≤ c) : (L.flatMap f).length ≤ c*L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := h a
    omega

private theorem walkBound (dirs : List GridDirection) (p : Point) (a b : Bool)
    (c : Point → GridDirection → Bool) :
    (generateHostWalk p a b c dirs).length ≤ 2*dirs.length+1 := by
  have conn (x : Point) (i j : Bool) : (internalConnector x i j).length ≤ 1 := by
    cases i <;> cases j <;> simp [internalConnector]
  induction dirs generalizing p a with
  | nil => exact conn p a b
  | cons d ds ih =>
    simp only [generateHostWalk,List.length_append,List.length_cons]
    have := ih (gridNext p d) (!(gridExitSide d))
    have := conn p a (gridExitSide d)
    omega

namespace GridDrawing
variable {α : Type}
def inputSteps (D : GridDrawing α) := (D.edges.map (fun e => (D.g e).dirs.length)).sum

theorem hostListBound (D : GridDrawing α) :
    D.marks.length ≤ 2*D.inputSteps+D.edges.length := by
  have per (g : GridEdgeInput) : g.routes.length ≤ 2*g.dirs.length+1 := by
    have eqn (w : List DirectedHost) : (oneDetourWalk w).length=w.length := by
      cases w <;> simp [oneDetourWalk]
    simp only [GridEdgeInput.routes,List.length_map,eqn]
    exact walkBound .. 
  unfold marks inputSteps
  generalize D.edges = L
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,List.sum_cons]
    have := per (D.g e)
    omega

theorem outputSizeBound (D : GridDrawing α) :
    D.outputEdges.length ≤ 56*(D.n+46*(2*D.inputSteps+D.edges.length)) := by
  have r := flatBound (fun e : RoutedHost =>
    (List.range (routeSteps e.detour+1)).map (routeVertex e))
    (routeHostList (D.marks.map RoutedHost.host) (familyChoice D.marks)) 46
    (by intro e; cases h : e.detour <;> simp [routeSteps,h])
  simp only [routeHostList,List.length_map] at r
  have reg : D.regionList.length ≤ D.n+46*D.marks.length := by
    simp only [regionList,List.length_append,List.length_map,List.length_range]
    simpa only [routeHostList] using Nat.add_le_add_left r D.n
  have haloBound := flatBound halo D.regionList 7 (by intro p; simp [halo])
  have cand := uniqueLen (D.regionList.flatMap halo)
  have out := flatBound (fun p => [e0 p,e1 p,e2 p,e3 p,e4 p,e5 p,e6 p,e7 p]) D.candidates 8
    (by intro p; simp)
  change D.outputEdges.length ≤ 8*D.candidates.length at out
  change D.candidates.length ≤ _ at cand
  have := D.hostListBound
  omega

theorem legal_square_on_each_edge (D : GridDrawing α) (e : Edge) (he : e∈D.outputEdges) :
    ∃ a, integerBoxEdge a e ∧ ∀ f, integerBoxEdge a f → f∈D.outputEdges := by
  obtain ⟨q,hq,h⟩ := (D.output_edges_spec e).1 he
  exact ⟨brickAnchor q,(integer_box_at_brick q e).2 h,fun f hf =>
    (D.output_edges_spec f).2 ⟨q,hq,(integer_box_at_brick q f).1 hf⟩⟩

theorem drawn_certificate_reduction (D : GridDrawing α) (k : Nat) :
    (∃ I : List (Fin D.outputEdges.length), I.length ≤ D.outputEdges.length ∧
       checkCertificate D.outputEdges (D.forced.length+((D.edges.map D.offset).sum+min k D.n)) I = true)
    ↔ HasOriginalVC (D.edges.map (fun e => (D.u e,D.v e))) k :=
  (bounded_certificate_iff ..).symm.trans (D.integer_square_reduction k)

theorem cubic_drawing_output_bound (D : GridDrawing α)
    (hlen : D.inputSteps ≤ 3*D.n*D.edges.length) (hdeg : D.edges.length ≤ 2*D.n) :
    D.outputEdges.length ≤ 56*(D.n+46*(12*(D.n*D.n)+2*D.n)) := by
  have h := Nat.mul_le_mul_left (3*D.n) hdeg
  have hs : D.inputSteps ≤ 6*(D.n*D.n) := by
    calc D.inputSteps ≤ 3*D.n*(2*D.n) := Nat.le_trans hlen h
         _ = 6*(D.n*D.n) := by simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have := D.outputSizeBound
  omega
end GridDrawing

def InBox (b : Int) (x : Point) : Prop :=
  -b ≤ x.1 ∧ x.1 ≤ b ∧ -b ≤ x.2 ∧ x.2 ≤ b

private theorem slotBox {b : Int} {x : Point} (hx : InBox b x) (s : Bool) :
    InBox (3*b+2) (hostSlot (x,s)) := by
  cases s <;> simp [InBox,hostSlot,aOf,bOf,anchorA,anchorB] at * <;> omega

private theorem routeBox (e : RoutedHost) (t : Nat) (ht : t ≤ routeSteps e.detour)
    (b : Int) (hx : InBox b e.host.start) : InBox (40*b+50) (routeVertex e t) := by
  have core : InBox 50 (orientPoint e.host.direction.val (canonicalRoutePoint e.detour t)) := by
    have di := e.host.direction.isLt
    have hd : e.host.direction.val=0 ∨ e.host.direction.val=1 ∨ e.host.direction.val=2 := by omega
    rcases hd with h | h | h <;> rw [h] <;> cases hb : e.detour <;>
      simp [hb,routeSteps] at ht <;>
      simp [canonicalRoutePoint,roofParam] <;> (repeat' split) <;> simp [InBox,orientPoint] <;> omega
  unfold InBox at *
  simp only [routeVertex,hostPlaced,shiftPoint,scaledAnchor]
  omega

theorem GridDrawing.outputCoordinateBound {α : Type} (D : GridDrawing α) (b : Int)
    (hv : ∀ i, i<D.n → InBox b (D.pos i))
    (hw : ∀ i, ∀ x∈gridWalkVertices (D.g i).start (D.g i).dirs, InBox b x)
    (e : Edge) (he : e∈D.outputEdges) :
    InBox (360*b+400) (unitEnds e).1 ∧ InBox (360*b+400) (unitEnds e).2 := by
  classical
  have hr : routeHostList (D.marks.map RoutedHost.host) (familyChoice D.marks)=D.marks :=
    global_choice_from_grid_ports D.edges D.g D.ports (fun i _ => D.simple i)
      (fun i _ j _ => D.once i j) D.degree (fun i _ j _ => D.meeting i j)
  have reg (x : Point) (hx : x∈D.regionList) : InBox (120*b+130) x := by
    simp only [GridDrawing.regionList,List.mem_append,hr,List.mem_map,List.mem_flatMap,
      List.mem_range] at hx
    rcases hx with ⟨i,hi,rfl⟩ | ⟨r,hm,hh⟩
    · have h := slotBox (hv i hi) (repSide (D.ports (D.pos i)))
      simp only [InBox,GridDrawing.slot,scaledAnchor] at *
      omega
    · obtain ⟨t,ht,rfl⟩ := hh
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hm
      have orig := simple_host_chain_incident_mem ((D.g i).marked_chain (D.simple i)) r hi
        r.host.start (Or.inl rfl)
      obtain ⟨tag,htag,hslot⟩ := List.mem_map.mp orig
      have bounded := slotBox (hw i tag.1 (generated_tag_origin _ _ _ _ _ htag)) tag.2
      change InBox _ (hostSlot tag) at bounded
      rw [hslot] at bounded
      have h := routeBox r t (by omega) _ bounded
      unfold InBox at *
      omega
  obtain ⟨p,hp,hedge⟩ := List.mem_flatMap.mp he
  obtain ⟨x,hx,hhalo⟩ := List.mem_flatMap.mp (((unique_points_spec _).2 _).1 hp)
  have h := reg x hx
  have hpBox : InBox (120*b+131) p := by
    simp only [halo,List.mem_cons,List.not_mem_nil,or_false] at hhalo
    rcases hhalo with h|h|h|h|h|h|h <;> subst p <;> simp [InBox] at * <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with h|h|h|h|h|h|h|h <;> subst e <;>
    simp only [InBox,unitEnds,e0,e1,e2,e3,e4,e5,e6,e7] at * <;> omega

#print axioms bounded_certificate_iff
#print axioms GridDrawing.outputCoordinateBound
#print axioms GridDrawing.outputSizeBound
#print axioms GridDrawing.legal_square_on_each_edge
#print axioms GridDrawing.drawn_certificate_reduction
#print axioms GridDrawing.cubic_drawing_output_bound
end SquareCover
