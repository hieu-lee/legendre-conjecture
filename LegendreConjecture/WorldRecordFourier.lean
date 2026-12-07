module

public import LegendreConjecture.Fourier.CertVerifier
public import Mathlib.Tactic

/-!
# Certified RH & GRH Prime-Gap World-Record Fourier Theorems

This file formally proves in Lean 4 (with zero `sorry` and zero custom axioms) all three
world-record Fourier extremal bounds using explicit rational degree-24 Laguerre–Hermite
eigenbasis witnesses:

1. **Wave 2 RH & GRH Arithmetic-Progression World Record (`A = 336/109`, Bourgain 2017)**:
   `∃ F : ℝ → ℝ, AdmissibleTestFn F ∧ (120767 / 100000 : ℝ) < fourierRatio (336 / 109) F ∧`
   `(fourierRatio (336 / 109) F)⁻¹ < (82804 / 100000 : ℝ)`.
2. **Wave 3B RH Prime-Gap World Record (`A = 3`, Liu–Wu 1999 eq. (3.1))**:
   `∃ F : ℝ → ℝ, AdmissibleTestFn F ∧ (121179 / 100000 : ℝ) < fourierRatio 3 F ∧`
   `(fourierRatio 3 F)⁻¹ < (82523 / 100000 : ℝ)`.
3. **Wave 7B RH Prime-Gap World Record (`A = 593/200 = 2.965`, Depth 3+4+5+6 Buchstab–Bourgain)**:
   `∃ F : ℝ → ℝ, AdmissibleTestFn F ∧ (121362 / 100000 : ℝ) < fourierRatio (593 / 200) F ∧`
   `(fourierRatio (593 / 200) F)⁻¹ < (82398 / 100000 : ℝ)`.
-/

@[expose] public section

namespace WorldRecordFourier

open Fourier

def bourgain_c : List ℚ := [
  1, (54899 / 125000), (27707 / 500000), (-15381 / 250000), (-16707 / 1000000),
  (3571 / 250000), (103 / 40000), (-1019 / 250000), (-147 / 1000000), (1187 / 1000000),
  (-61 / 500000), (-3 / 8000), (89 / 1000000), (13 / 100000), (-11 / 200000), (-9 / 200000),
  (3 / 100000), (7 / 500000), (-3 / 200000), (-1 / 250000), (7 / 1000000), 0, (-3 / 1000000),
  0, (1 / 1000000)
]

def bourgain_P : QPoly := laguerreCombo bourgain_c
def bourgain_Q : QPoly := laguerreDualCombo bourgain_c

def bourgain_Gp : ℚ := (57248362794231502439 / 70368744177664000000)
def bourgain_Sp : QPoly := [
  (-349100541744281 / 858993459200000), (-5232177919359249 / 2199023255552000000),
  (97417561375664483 / 2748779069440000000), (89141601688647199 / 28862180229120000000),
  (-1549103318811529 / 5411658792960000000), (-1757058688643989 / 7441030840320000000),
  (2732819063685559 / 193466801848320000000), (24862810444946179 / 1451001013862400000000),
  (-70780851296299 / 3441269145600000000), (14097713780798849 / 1220503456972800000000),
  (-5379352985768413 / 1281528629821440000000),
  (80641490432373341 / 73687896214732800000000),
  (-88282120208720267 / 414494416207872000000000),
  (58942393346820761 / 1865224872935424000000000),
  (-3371386996583141 / 932612436467712000000000), (11487561788449 / 35869709094912000000000),
  (-41222838617 / 1878430810756500000000), (9721152961717 / 8415370032189120000000000),
  (-96941858207 / 2103842508047280000000000), (477518579 / 350640418007880000000000),
  (-19909 / 692053456594500000000), (83 / 202916908569375000000),
  (-47 / 13447856940643125000000), (1 / 73963213173537187500000)
]

def bourgain_Gq : ℚ := (85846679173923001959 / 70368744177664000000)
def bourgain_Sq : QPoly := [
  (349100541744281 / 858993459200000), (480615997438952653 / 6597069766656000000),
  (-74270874449556439 / 8246337208320000000), (-197432499431344609 / 28862180229120000000),
  (-5623428045235081 / 5411658792960000000), (2530741323316331 / 7441030840320000000),
  (-7765881361337461 / 38693360369664000000), (216328671565765379 / 1451001013862400000000),
  (-1676764350259373 / 24088884019200000000), (89845099247947907 / 3661510370918400000000),
  (-11157240900795859 / 1647679666913280000000),
  (139539115577648467 / 94741580847513600000000),
  (-2150331854834299 / 8459069718528000000000),
  (9297600385562719 / 266460696133632000000000),
  (-3546674087176933 / 932612436467712000000000),
  (152771338861997 / 466306218233856000000000), (-8314447133 / 375686162151300000000),
  (9743966842037 / 8415370032189120000000000), (-96978128287 / 2103842508047280000000000),
  (477518579 / 350640418007880000000000), (-19909 / 692053456594500000000),
  (83 / 202916908569375000000), (-47 / 13447856940643125000000),
  (1 / 73963213173537187500000)
]

def bourgain_segsP : List SegKind := [
  SegKind.pos 0 (5707 / 5000),
  SegKind.box (5707 / 5000) (114143 / 100000) (1 / 5000),
  SegKind.neg (114143 / 100000) (193979 / 100000),
  SegKind.box (193979 / 100000) (96991 / 50000) (1 / 2500),
  SegKind.pos (96991 / 50000) (67511 / 25000),
  SegKind.box (67511 / 25000) (270047 / 100000) (17 / 10000),
  SegKind.neg (270047 / 100000) (169599 / 50000),
  SegKind.box (169599 / 50000) (339201 / 100000) (171 / 10000),
  SegKind.pos (339201 / 100000) (49047 / 12500),
  SegKind.box (49047 / 12500) (392379 / 100000) (619 / 5000),
  SegKind.neg (392379 / 100000) (213783 / 50000),
  SegKind.box (213783 / 50000) (427569 / 100000) (3507 / 5000),
  SegKind.pos (427569 / 100000) (464439 / 100000),
  SegKind.box (464439 / 100000) (232221 / 50000) (3897 / 625),
  SegKind.neg (232221 / 50000) (511071 / 100000),
  SegKind.box (511071 / 100000) (255537 / 50000) (1600781 / 10000),
  SegKind.pos (255537 / 50000) (273279 / 50000),
  SegKind.box (273279 / 50000) (546561 / 100000) (11406167 / 5000),
  SegKind.neg (546561 / 100000) (58159 / 10000),
  SegKind.box (58159 / 10000) (581593 / 100000) (233205401 / 5000)
]
def bourgain_tailPosP : Bool := true
def bourgain_RP : ℚ := 7
def bourgain_L1_ub : ℚ := (22481543 / 25000000)

def bourgain_segsQ : List SegKind := [
  SegKind.pos (35449077 / 20000000) (118577 / 50000),
  SegKind.box (118577 / 50000) (237157 / 100000) (9 / 10000),
  SegKind.neg (237157 / 100000) (306281 / 100000),
  SegKind.box (306281 / 100000) (76571 / 25000) (13 / 10000),
  SegKind.pos (76571 / 25000) (162741 / 50000),
  SegKind.box (162741 / 50000) (65097 / 20000) (9 / 5000),
  SegKind.neg (65097 / 20000) (38023 / 10000),
  SegKind.box (38023 / 10000) (380233 / 100000) (71 / 5000),
  SegKind.pos (380233 / 100000) (200687 / 50000),
  SegKind.box (200687 / 50000) (401377 / 100000) (91 / 2000),
  SegKind.neg (401377 / 100000) (448587 / 100000),
  SegKind.box (448587 / 100000) (44859 / 10000) (6201 / 10000),
  SegKind.pos (44859 / 10000) (235391 / 50000),
  SegKind.box (235391 / 50000) (94157 / 20000) (22413 / 10000),
  SegKind.neg (94157 / 20000) (102947 / 20000),
  SegKind.box (102947 / 20000) (257369 / 50000) (223453 / 5000),
  SegKind.pos (257369 / 50000) (534139 / 100000),
  SegKind.box (534139 / 100000) (267071 / 50000) (473101 / 2500),
  SegKind.neg (267071 / 50000) (575251 / 100000),
  SegKind.box (575251 / 100000) (287627 / 50000) (25055177 / 2500),
  SegKind.pos (287627 / 50000) (5983 / 1000),
  SegKind.box (5983 / 1000) (598303 / 100000) (27226999 / 200),
  SegKind.neg (598303 / 100000) (338581 / 50000),
  SegKind.box (338581 / 50000) (135433 / 20000) (3128549288183 / 2500)
]
def bourgain_tailPosQ : Bool := true
def bourgain_RQ : ℚ := 8
def bourgain_tail_ub : ℚ := (4345137 / 100000000)

def lw31_c : List ℚ := [
  1, (2215683 / 5000000), (123119 / 2000000), (-36413 / 625000), (-185351 / 10000000),
  (1571 / 125000), (34843 / 10000000), (-35419 / 10000000), (-3061 / 5000000),
  (10683 / 10000000), (853 / 10000000), (-3627 / 10000000), (1 / 1250000), (277 / 2000000),
  (-157 / 10000000), (-549 / 10000000), (137 / 10000000), (107 / 5000000), (-11 / 1250000),
  (-41 / 5000000), (49 / 10000000), (29 / 10000000), (-27 / 10000000), (-1 / 1000000),
  (7 / 5000000)
]

def lw31_P : QPoly := laguerreCombo lw31_c
def lw31_Q : QPoly := laguerreDualCombo lw31_c

def lw31_Gp : ℚ := (285989444647947450481 / 351843720888320000000)
def lw31_Sp : QPoly := [
  (-905406200506841769 / 2199023255552000000), (35911929812074313 / 10995116277760000000),
  (497081334935564721 / 13743895347200000000), (128499088415123171 / 48103633715200000000),
  (-44220716374551019 / 81174881894400000000), (-5047802686168141 / 111615462604800000000),
  (-368030558174582053 / 2902002027724800000000),
  (2085815570505516671 / 21765015207936000000000),
  (-152211217865586961 / 2890666082304000000000), (988285666093499 / 45883588608000000000),
  (-100265582537955049 / 15175996932096000000000),
  (24624258418275331 / 15865814974464000000000),
  (-30817864648983491 / 109077477949440000000000),
  (6570328801762151 / 163616216924160000000000),
  (-366027120584171 / 81808108462080000000000), (1776291582811 / 4544894914560000000000),
  (-562325058941 / 21091152962880000000000), (41581901891 / 29527614148032000000000),
  (-6283906507 / 110728553055120000000000), (215186977 / 126230550482836800000000),
  (-1909879 / 51904009244587500000000), (44141 / 82181347970596875000000),
  (-3499 / 739632131735371875000000), (1 / 52830866552526562500000)
]

def lw31_Gq : ℚ := (430854436729042133521 / 351843720888320000000)
def lw31_Sq : QPoly := [
  (905406200506841769 / 2199023255552000000), (20100192217089407 / 263882790666240000),
  (-66296913773361761 / 8246337208320000000), (-184825789248551483 / 28862180229120000000),
  (-3439112238336983 / 3246995275776000000), (47948737871084353 / 111615462604800000000),
  (-76674770943901481 / 223230925209600000000), (87121806553381631 / 334846387814400000000),
  (-836794252920409 / 6353112268800000000), (13992906359266381 / 281654643916800000000),
  (-105597152744117861 / 7393434402816000000000),
  (269050859279313061 / 85024495632384000000000),
  (-86963144194995877 / 159420929310720000000000),
  (686244750810438623 / 9326124364677120000000000),
  (-2792238296648351 / 358697090949120000000000),
  (300834602300927 / 466306218233856000000000),
  (-50107529822731 / 1202195718884160000000000),
  (87488558866651 / 42076850160945600000000000),
  (-829820937901 / 10519212540236400000000000), (35094411853 / 15778818810354600000000000),
  (-44336009 / 986176175647162500000000), (50441 / 82181347970596875000000),
  (-3739 / 739632131735371875000000), (1 / 52830866552526562500000)
]

def lw31_segsP : List SegKind := [
  SegKind.pos 0 (56861 / 50000),
  SegKind.box (56861 / 50000) (4549 / 4000) (1 / 5000),
  SegKind.neg (4549 / 4000) (24143 / 12500),
  SegKind.box (24143 / 12500) (193147 / 100000) (3 / 10000),
  SegKind.pos (193147 / 100000) (268479 / 100000),
  SegKind.box (268479 / 100000) (134241 / 50000) (1 / 625),
  SegKind.neg (134241 / 50000) (83999 / 25000),
  SegKind.box (83999 / 25000) (335999 / 100000) (101 / 10000),
  SegKind.pos (335999 / 100000) (77223 / 20000),
  SegKind.box (77223 / 20000) (193059 / 50000) (657 / 10000),
  SegKind.neg (193059 / 50000) (420089 / 100000),
  SegKind.box (420089 / 100000) (105023 / 25000) (3869 / 10000),
  SegKind.pos (105023 / 25000) (229087 / 50000),
  SegKind.box (229087 / 50000) (458177 / 100000) (39163 / 10000),
  SegKind.neg (458177 / 100000) (25127 / 5000),
  SegKind.box (25127 / 5000) (502543 / 100000) (728007 / 10000),
  SegKind.pos (502543 / 100000) (537609 / 100000),
  SegKind.box (537609 / 100000) (134403 / 25000) (4948317 / 5000),
  SegKind.neg (134403 / 25000) (14243 / 2500),
  SegKind.box (14243 / 2500) (569723 / 100000) (67016121 / 5000),
  SegKind.pos (569723 / 100000) (303523 / 50000),
  SegKind.box (303523 / 50000) (607049 / 100000) (265843149 / 400),
  SegKind.neg (607049 / 100000) (651533 / 100000),
  SegKind.box (651533 / 100000) (40721 / 6250) (471700179219 / 5000)
]
def lw31_tailPosP : Bool := true
def lw31_RP : ℚ := 8
def lw31_L1_ub : ℚ := (2240197 / 2500000)

def lw31_segsQ : List SegKind := [
  SegKind.pos (35449077 / 20000000) (29933 / 12500),
  SegKind.box (29933 / 12500) (239467 / 100000) (9 / 10000),
  SegKind.neg (239467 / 100000) (30967 / 10000),
  SegKind.box (30967 / 10000) (309673 / 100000) (1 / 625),
  SegKind.pos (309673 / 100000) (165027 / 50000),
  SegKind.box (165027 / 50000) (330057 / 100000) (1 / 400),
  SegKind.neg (330057 / 100000) (385347 / 100000),
  SegKind.box (385347 / 100000) (7707 / 2000) (63 / 2500),
  SegKind.pos (7707 / 2000) (101937 / 25000),
  SegKind.box (101937 / 25000) (407751 / 100000) (327 / 5000),
  SegKind.neg (407751 / 100000) (454161 / 100000),
  SegKind.box (454161 / 100000) (113541 / 25000) (8761 / 10000),
  SegKind.pos (113541 / 25000) (19161 / 4000),
  SegKind.box (19161 / 4000) (119757 / 25000) (34789 / 10000),
  SegKind.neg (119757 / 25000) (513359 / 100000),
  SegKind.box (513359 / 100000) (256681 / 50000) (421173 / 10000),
  SegKind.pos (256681 / 50000) (271549 / 50000),
  SegKind.box (271549 / 50000) (543101 / 100000) (531469 / 1000),
  SegKind.neg (543101 / 100000) (288571 / 50000),
  SegKind.box (288571 / 50000) (115429 / 20000) (108293983 / 10000),
  SegKind.pos (115429 / 20000) (607989 / 100000),
  SegKind.box (607989 / 100000) (75999 / 12500) (2840642851 / 10000),
  SegKind.neg (75999 / 12500) (166189 / 25000),
  SegKind.box (166189 / 25000) (664759 / 100000) (2175316956137 / 10000)
]
def lw31_tailPosQ : Bool := true
def lw31_RQ : ℚ := 8
def lw31_tail_ub : ℚ := (4623293 / 100000000)

def depth56_c : List ℚ := [
  1, (111221 / 250000), (4019 / 62500), (-56767 / 1000000), (-19293 / 1000000),
  (2949 / 250000), (1917 / 500000), (-411 / 125000), (-787 / 1000000), (997 / 1000000),
  (41 / 250000), (-43 / 125000), (-7 / 200000), (67 / 500000), 0,
  (-11 / 200000), (3 / 500000), (11 / 500000), (-1 / 200000), (-9 / 1000000),
  (1 / 250000), (3 / 1000000), (-1 / 500000), (-1 / 1000000), (1 / 1000000)
]

def depth56_P : QPoly := laguerreCombo depth56_c
def depth56_Q : QPoly := laguerreDualCombo depth56_c

def depth56_Gp : ℚ := (457404874736077123 / 562949953421312000)
def depth56_Sp : QPoly := [
  (-910652688714370781 / 2199023255552000000), (38525897646227521 / 6597069766656000000),
  (301004464291956293 / 8246337208320000000), (69145041444182903 / 28862180229120000000),
  (-2933545114951163 / 5411658792960000000), (-19499799238573 / 232532213760000000),
  (-16671632777859457 / 193466801848320000000), (13172469736331461 / 207285859123200000000),
  (-6419021783944307 / 192711072153600000000), (48319393595264431 / 3661510370918400000000),
  (-8464792724258327 / 2135881049702400000000), (3710182246020569 / 4019339793530880000000),
  (-69765949451024311 / 414494416207872000000000), (45018372071036753 / 1865224872935424000000000),
  (-2542574212355813 / 932612436467712000000000), (112931316075133 / 466306218233856000000000),
  (-4046902567093 / 240439143776832000000000), (7628753207689 / 8415370032189120000000000),
  (-26130099953 / 701280836015760000000000), (3601202147 / 3155763762070920000000000),
  (-260461 / 10380801848917500000000), (18371 / 49308808782358125000000),
  (-29 / 8701554491004375000000), (1 / 73963213173537187500000)
]

def depth56_Gq : ℚ := (86316495380869505367 / 70368744177664000000)
def depth56_Sq : QPoly := [
  (910652688714370781 / 2199023255552000000), (512278088006581513 / 6597069766656000000),
  (-12533195127967223 / 1649267441664000000), (-5083460140800211 / 824633720832000000),
  (-35275800822713 / 30923764531200000), (269814079518719 / 531502202880000000),
  (-10676212936145831 / 27638114549760000000), (381383567524987939 / 1451001013862400000000),
  (-23716392714830909 / 192711072153600000000), (7616641947498187 / 174357636710400000000),
  (-691823294415183781 / 57668788341964800000000), (13641599139290833 / 5305528527460761600000),
  (-179506878073297631 / 414494416207872000000000),
  (107245008722543873 / 1865224872935424000000000),
  (-5611020557153573 / 932612436467712000000000), (230677787155741 / 466306218233856000000000),
  (-7635006326923 / 240439143776832000000000), (13248700526353 / 8415370032189120000000000),
  (-13868786227 / 233760278671920000000000), (5237887379 / 3155763762070920000000000),
  (-6557611 / 197235235129432500000000), (1303 / 2900518163668125000000),
  (-541 / 147926426347074375000000), (1 / 73963213173537187500000)
]

def depth56_segsP : List SegKind := [
  SegKind.pos 0 (3548 / 3125),
  SegKind.box (3548 / 3125) (113539 / 100000) (1 / 5000),
  SegKind.neg (113539 / 100000) (192771 / 100000),
  SegKind.box (192771 / 100000) (96387 / 50000) (3 / 10000),
  SegKind.pos (96387 / 50000) (66943 / 25000),
  SegKind.box (66943 / 25000) (10711 / 4000) (1 / 1250),
  SegKind.neg (10711 / 4000) (167267 / 50000),
  SegKind.box (167267 / 50000) (334537 / 100000) (4 / 625),
  SegKind.pos (334537 / 100000) (383437 / 100000),
  SegKind.box (383437 / 100000) (4793 / 1250) (17 / 500),
  SegKind.neg (4793 / 1250) (208691 / 50000),
  SegKind.box (208691 / 50000) (83477 / 20000) (281 / 2000),
  SegKind.pos (83477 / 20000) (56979 / 12500),
  SegKind.box (56979 / 12500) (91167 / 20000) (19077 / 10000),
  SegKind.neg (91167 / 20000) (500769 / 100000),
  SegKind.box (500769 / 100000) (125193 / 25000) (40973 / 1000),
  SegKind.pos (125193 / 25000) (133439 / 25000),
  SegKind.box (133439 / 25000) (533759 / 100000) (4264947 / 10000),
  SegKind.neg (533759 / 100000) (568251 / 100000),
  SegKind.box (568251 / 100000) (284127 / 50000) (50985143 / 5000),
  SegKind.pos (284127 / 50000) (309127 / 50000),
  SegKind.pos (309127 / 50000) (334127 / 50000)
]
def depth56_tailPosP : Bool := true
def depth56_RP : ℚ := 8
def depth56_L1_ub : ℚ := (22367099 / 25000000)

def depth56_segsQ : List SegKind := [
  SegKind.pos (35449077 / 20000000) (240497 / 100000),
  SegKind.box (240497 / 100000) (481 / 200) (3 / 5000),
  SegKind.neg (481 / 200) (311201 / 100000),
  SegKind.box (311201 / 100000) (77801 / 25000) (1 / 1000),
  SegKind.pos (77801 / 25000) (166061 / 50000),
  SegKind.box (166061 / 50000) (2657 / 800) (9 / 5000),
  SegKind.neg (2657 / 800) (387819 / 100000),
  SegKind.box (387819 / 100000) (193911 / 50000) (139 / 10000),
  SegKind.pos (193911 / 50000) (20549 / 5000),
  SegKind.box (20549 / 5000) (410983 / 100000) (119 / 2500),
  SegKind.neg (410983 / 100000) (229101 / 50000),
  SegKind.box (229101 / 50000) (91641 / 20000) (68 / 125),
  SegKind.pos (91641 / 20000) (60213 / 12500),
  SegKind.box (60213 / 12500) (481707 / 100000) (6423 / 2500),
  SegKind.neg (481707 / 100000) (145041 / 25000),
  SegKind.box (145041 / 25000) (580167 / 100000) (53087543 / 5000),
  SegKind.pos (580167 / 100000) (156449 / 25000),
  SegKind.box (156449 / 25000) (625799 / 100000) (8488263403 / 10000),
  SegKind.neg (625799 / 100000) (664897 / 100000),
  SegKind.box (664897 / 100000) (6649 / 1000) (745395800129 / 10000)
]
def depth56_tailPosQ : Bool := true
def depth56_RQ : ℚ := 8
def depth56_tail_ub : ℚ := (4749401 / 100000000)

/-! ### Kernel-Verified Certificate Checks for Bourgain (`A = 336/109`) -/

theorem bourgain_fourier_eq :
    QPoly.polyEq (fourierPoly bourgain_P) bourgain_Q = true := by decide +kernel

theorem bourgain_antideriv_P :
    antiderivCheck bourgain_P bourgain_Gp bourgain_Sp = true := by decide +kernel

theorem bourgain_antideriv_Q :
    antiderivCheck bourgain_Q bourgain_Gq bourgain_Sq = true := by decide +kernel

theorem bourgain_L1_check :
    checkAbsBound bourgain_P bourgain_Gp bourgain_Sp
      bourgain_segsP bourgain_tailPosP bourgain_RP bourgain_L1_ub = true := by decide +kernel

theorem bourgain_tail_check :
    checkTailPosBound bourgain_Q bourgain_Gq bourgain_Sq
      bourgain_segsQ bourgain_tailPosQ bourgain_RQ bourgain_tail_ub = true := by decide +kernel

/-- **Certified RH Primes & GRH Arithmetic-Progression World Record (`A = 336/109`)**:
There exists an explicit even `L¹(ℝ)` Schwartz function `F` (the degree-24 Laguerre–Hermite
witness `gaussianFn bourgain_P`) whose Fourier transform is real-valued and satisfies:
- `fourierRatio (336/109) F > 1.20767`, and
- `1 / fourierRatio (336/109) F < 0.82804`. -/
theorem world_record_bourgain_336_109 :
    ∃ F : ℝ → ℝ, AdmissibleTestFn F ∧
      (120767 / 100000 : ℝ) < fourierRatio (336 / 109 : ℝ) F ∧
      (fourierRatio (336 / 109 : ℝ) F)⁻¹ < (82804 / 100000 : ℝ) := by
  have hcert := world_record_of_cert
    (A := 336 / 109) (L1_ub := bourgain_L1_ub) (tail_ub := bourgain_tail_ub)
    (c := 12076715 / 10000000) (p := bourgain_P) (q := bourgain_Q)
    (by norm_num)
    bourgain_fourier_eq
    (integral_abs_le_of_check bourgain_L1_check)
    (integral_posPart_tail_le_of_check bourgain_tail_check)
    (by decide +kernel)
    (by norm_num [bourgain_L1_ub])
    (by norm_num)
    (by decide +kernel)
  refine ⟨gaussianFn bourgain_P, hcert.1, ?_, ?_⟩
  · have hlo : (120767 / 100000 : ℝ) < ((12076715 / 10000000 : ℚ) : ℝ) := by norm_num
    have h1 : ((12076715 / 10000000 : ℚ) : ℝ) <
        fourierRatio (336 / 109 : ℝ) (gaussianFn bourgain_P) := by simpa using hcert.2.1
    exact lt_trans hlo h1
  · have hinv : ((12076715 / 10000000 : ℚ) : ℝ)⁻¹ < (82804 / 100000 : ℝ) := by norm_num
    have h2 : (fourierRatio (336 / 109 : ℝ) (gaussianFn bourgain_P))⁻¹ <
        ((12076715 / 10000000 : ℚ) : ℝ)⁻¹ := by simpa using hcert.2.2
    exact lt_trans h2 hinv

/-! ### Kernel-Verified Certificate Checks for Liu–Wu (`A = 3`) -/

theorem lw31_fourier_eq :
    QPoly.polyEq (fourierPoly lw31_P) lw31_Q = true := by decide +kernel

theorem lw31_antideriv_P :
    antiderivCheck lw31_P lw31_Gp lw31_Sp = true := by decide +kernel

theorem lw31_antideriv_Q :
    antiderivCheck lw31_Q lw31_Gq lw31_Sq = true := by decide +kernel

theorem lw31_L1_check :
    checkAbsBound lw31_P lw31_Gp lw31_Sp
      lw31_segsP lw31_tailPosP lw31_RP lw31_L1_ub = true := by decide +kernel

theorem lw31_tail_check :
    checkTailPosBound lw31_Q lw31_Gq lw31_Sq
      lw31_segsQ lw31_tailPosQ lw31_RQ lw31_tail_ub = true := by decide +kernel

/-- **Certified Wave 3B RH Prime-Gap World Record (`A = 3`)**:
There exists an explicit even `L¹(ℝ)` Schwartz function `F` (the degree-24 Laguerre–Hermite
witness `gaussianFn lw31_P`) whose Fourier transform is real-valued and satisfies:
- `fourierRatio 3 F > 1.21179`, and
- `1 / fourierRatio 3 F < 0.82523`. -/
theorem world_record_lw31_A_3 :
    ∃ F : ℝ → ℝ, AdmissibleTestFn F ∧
      (121179 / 100000 : ℝ) < fourierRatio (3 : ℝ) F ∧
      (fourierRatio (3 : ℝ) F)⁻¹ < (82523 / 100000 : ℝ) := by
  have hcert := world_record_of_cert
    (A := 3) (L1_ub := lw31_L1_ub) (tail_ub := lw31_tail_ub)
    (c := 121179 / 100000) (p := lw31_P) (q := lw31_Q)
    (by norm_num)
    lw31_fourier_eq
    (integral_abs_le_of_check lw31_L1_check)
    (integral_posPart_tail_le_of_check lw31_tail_check)
    (by decide +kernel)
    (by norm_num [lw31_L1_ub])
    (by norm_num)
    (by decide +kernel)
  refine ⟨gaussianFn lw31_P, hcert.1, ?_, ?_⟩
  · simpa using hcert.2.1
  · have hinv : ((121179 / 100000 : ℚ) : ℝ)⁻¹ < (82523 / 100000 : ℝ) := by norm_num
    have h2 : (fourierRatio (3 : ℝ) (gaussianFn lw31_P))⁻¹ <
        ((121179 / 100000 : ℚ) : ℝ)⁻¹ := by simpa using hcert.2.2
    exact lt_trans h2 hinv

/-! ### Kernel-Verified Certificate Checks for Wave 7B Depth 3+4+5+6 (`A = 593/200`) -/

theorem depth56_fourier_eq :
    QPoly.polyEq (fourierPoly depth56_P) depth56_Q = true := by decide +kernel

theorem depth56_antideriv_P :
    antiderivCheck depth56_P depth56_Gp depth56_Sp = true := by decide +kernel

theorem depth56_antideriv_Q :
    antiderivCheck depth56_Q depth56_Gq depth56_Sq = true := by decide +kernel

theorem depth56_L1_check :
    checkAbsBound depth56_P depth56_Gp depth56_Sp
      depth56_segsP depth56_tailPosP depth56_RP depth56_L1_ub = true := by decide +kernel

theorem depth56_tail_check :
    checkTailPosBound depth56_Q depth56_Gq depth56_Sq
      depth56_segsQ depth56_tailPosQ depth56_RQ depth56_tail_ub = true := by decide +kernel

/-- **Certified Wave 7B RH Prime-Gap World Record (`A = 593/200 = 2.965`)**:
There exists an explicit even `L¹(ℝ)` Schwartz function `F` (the degree-24 Laguerre–Hermite
witness `gaussianFn depth56_P`) whose Fourier transform is real-valued and satisfies:
- `fourierRatio (593/200) F > 1.21362`, and
- `1 / fourierRatio (593/200) F < 0.82398`. -/
theorem world_record_depth56_A_593_200 :
    ∃ F : ℝ → ℝ, AdmissibleTestFn F ∧
      (121362 / 100000 : ℝ) < fourierRatio (593 / 200 : ℝ) F ∧
      (fourierRatio (593 / 200 : ℝ) F)⁻¹ < (82398 / 100000 : ℝ) := by
  have hcert := world_record_of_cert
    (A := 593 / 200) (L1_ub := depth56_L1_ub) (tail_ub := depth56_tail_ub)
    (c := 1213625 / 1000000) (p := depth56_P) (q := depth56_Q)
    (by norm_num)
    depth56_fourier_eq
    (integral_abs_le_of_check depth56_L1_check)
    (integral_posPart_tail_le_of_check depth56_tail_check)
    (by decide +kernel)
    (by norm_num [depth56_L1_ub])
    (by norm_num)
    (by decide +kernel)
  refine ⟨gaussianFn depth56_P, hcert.1, ?_, ?_⟩
  · have hlo : (121362 / 100000 : ℝ) < ((1213625 / 1000000 : ℚ) : ℝ) := by norm_num
    have h1 : ((1213625 / 1000000 : ℚ) : ℝ) <
        fourierRatio (593 / 200 : ℝ) (gaussianFn depth56_P) := by simpa using hcert.2.1
    exact lt_trans hlo h1
  · have hinv : ((1213625 / 1000000 : ℚ) : ℝ)⁻¹ < (82398 / 100000 : ℝ) := by norm_num
    have h2 : (fourierRatio (593 / 200 : ℝ) (gaussianFn depth56_P))⁻¹ <
        ((1213625 / 1000000 : ℚ) : ℝ)⁻¹ := by simpa using hcert.2.2
    exact lt_trans h2 hinv

end WorldRecordFourier

/-- info: 'WorldRecordFourier.world_record_bourgain_336_109' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WorldRecordFourier.world_record_bourgain_336_109

/-- info: 'WorldRecordFourier.world_record_lw31_A_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WorldRecordFourier.world_record_lw31_A_3

/-- info: 'WorldRecordFourier.world_record_depth56_A_593_200' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WorldRecordFourier.world_record_depth56_A_593_200
