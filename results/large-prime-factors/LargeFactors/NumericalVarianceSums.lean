module

public import LargeFactors.FiniteIntegralVariance

/-! 将方差修正的整数和按连续行分段。每段由内核单独求值。
求和范围与常数由 checks/variance_table.py 生成。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Var

set_option maxHeartbeats 100000000

def PartialSum (a n v : ℕ) := (∑ i ∈ Finset.range n, value (a+i)) = v

theorem merge {a n m x y : ℕ} (h : PartialSum a n x) (g : PartialSum (a+n) m y) :
    PartialSum a (n+m) (x+y) := by
  unfold PartialSum at *
  rw [Finset.sum_range_add, h]
  simp only [add_assoc] at g
  rw [g]

theorem partialSum {a d x : ℕ} (h : block value d a = x) : PartialSum a (2^d) x := by
  rw [block_eq] at h
  exact h

private theorem sum0_64 : PartialSum 0 64 552336216080578616 :=
  partialSum (d := 6) (by decide +kernel)

private theorem sum64_64 : PartialSum 64 64 4880745872969564612 :=
  partialSum (d := 6) (by decide +kernel)

private theorem sum0_128 : PartialSum 0 128 5433082089050143228 :=
  merge (a := 0) (n := 64) (m := 64) (x := 552336216080578616) (y := 4880745872969564612)
    sum0_64 sum64_64

private theorem sum128_32 : PartialSum 128 32 5342664355561556633 :=
  partialSum (d := 5) (by decide +kernel)

private theorem sum160_32 : PartialSum 160 32 9402713839930587815 :=
  partialSum (d := 5) (by decide +kernel)

private theorem sum128_64 : PartialSum 128 64 14745378195492144448 :=
  merge (a := 128) (n := 32) (m := 32) (x := 5342664355561556633) (y := 9402713839930587815)
    sum128_32 sum160_32

private theorem sum192_32 : PartialSum 192 32 16427522649716665677 :=
  partialSum (d := 5) (by decide +kernel)

private theorem sum224_32 : PartialSum 224 32 28047200690265809418 :=
  partialSum (d := 5) (by decide +kernel)

private theorem sum192_64 : PartialSum 192 64 44474723339982475095 :=
  merge (a := 192) (n := 32) (m := 32) (x := 16427522649716665677) (y := 28047200690265809418)
    sum192_32 sum224_32

private theorem sum128_128 : PartialSum 128 128 59220101535474619543 :=
  merge (a := 128) (n := 64) (m := 64) (x := 14745378195492144448) (y := 44474723339982475095)
    sum128_64 sum192_64

private theorem sum0_256 : PartialSum 0 256 64653183624524762771 :=
  merge (a := 0) (n := 128) (m := 128) (x := 5433082089050143228) (y := 59220101535474619543)
    sum0_128 sum128_128

private theorem sum256_16 : PartialSum 256 16 20404737607009142909 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum272_16 : PartialSum 272 16 26077067588487114177 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum256_32 : PartialSum 256 32 46481805195496257086 :=
  merge (a := 256) (n := 16) (m := 16) (x := 20404737607009142909) (y := 26077067588487114177)
    sum256_16 sum272_16

private theorem sum288_16 : PartialSum 288 16 33070573167339749851 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum304_16 : PartialSum 304 16 41627576786796826164 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum288_32 : PartialSum 288 32 74698149954136576015 :=
  merge (a := 288) (n := 16) (m := 16) (x := 33070573167339749851) (y := 41627576786796826164)
    sum288_16 sum304_16

private theorem sum256_64 : PartialSum 256 64 121179955149632833101 :=
  merge (a := 256) (n := 32) (m := 32) (x := 46481805195496257086) (y := 74698149954136576015)
    sum256_32 sum288_32

private theorem sum320_16 : PartialSum 320 16 52024877432265409483 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum336_16 : PartialSum 336 16 64578717941218214953 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum320_32 : PartialSum 320 32 116603595373483624436 :=
  merge (a := 320) (n := 16) (m := 16) (x := 52024877432265409483) (y := 64578717941218214953)
    sum320_16 sum336_16

private theorem sum352_16 : PartialSum 352 16 79649345018391501255 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum368_16 : PartialSum 368 16 97646394671481432936 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum352_32 : PartialSum 352 32 177295739689872934191 :=
  merge (a := 352) (n := 16) (m := 16) (x := 79649345018391501255) (y := 97646394671481432936)
    sum352_16 sum368_16

private theorem sum320_64 : PartialSum 320 64 293899335063356558627 :=
  merge (a := 320) (n := 32) (m := 32) (x := 116603595373483624436) (y := 177295739689872934191)
    sum320_32 sum352_32

private theorem sum256_128 : PartialSum 256 128 415079290212989391728 :=
  merge (a := 256) (n := 64) (m := 64) (x := 121179955149632833101) (y := 293899335063356558627)
    sum256_64 sum320_64

private theorem sum384_16 : PartialSum 384 16 119034759650570533021 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum400_16 : PartialSum 400 16 144341640050241321438 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum384_32 : PartialSum 384 32 263376399700811854459 :=
  merge (a := 384) (n := 16) (m := 16) (x := 119034759650570533021) (y := 144341640050241321438)
    sum384_16 sum400_16

private theorem sum416_16 : PartialSum 416 16 174164306849337807462 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum432_16 : PartialSum 432 16 209178444295417510035 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum416_32 : PartialSum 416 32 383342751144755317497 :=
  merge (a := 416) (n := 16) (m := 16) (x := 174164306849337807462) (y := 209178444295417510035)
    sum416_16 sum432_16

private theorem sum384_64 : PartialSum 384 64 646719150845567171956 :=
  merge (a := 384) (n := 32) (m := 32) (x := 263376399700811854459) (y := 383342751144755317497)
    sum384_32 sum416_32

private theorem sum448_16 : PartialSum 448 16 250148378914461639222 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum464_16 : PartialSum 464 16 297937901894942735825 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum448_32 : PartialSum 448 32 548086280809404375047 :=
  merge (a := 448) (n := 16) (m := 16) (x := 250148378914461639222) (y := 297937901894942735825)
    sum448_16 sum464_16

private theorem sum480_16 : PartialSum 480 16 352842747135447468705 :=
  partialSum (d := 4) (by decide +kernel)

private theorem sum496_8 : PartialSum 496 8 195389901922557983635 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum504_8 : PartialSum 504 8 204011658838770094997 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum496_16 : PartialSum 496 16 399401560761328078632 :=
  merge (a := 496) (n := 8) (m := 8) (x := 195389901922557983635) (y := 204011658838770094997)
    sum496_8 sum504_8

private theorem sum480_32 : PartialSum 480 32 752244307896775547337 :=
  merge (a := 480) (n := 16) (m := 16) (x := 352842747135447468705) (y := 399401560761328078632)
    sum480_16 sum496_16

private theorem sum448_64 : PartialSum 448 64 1300330588706179922384 :=
  merge (a := 448) (n := 32) (m := 32) (x := 548086280809404375047) (y := 752244307896775547337)
    sum448_32 sum480_32

private theorem sum384_128 : PartialSum 384 128 1947049739551747094340 :=
  merge (a := 384) (n := 64) (m := 64) (x := 646719150845567171956) (y := 1300330588706179922384)
    sum384_64 sum448_64

private theorem sum256_256 : PartialSum 256 256 2362129029764736486068 :=
  merge (a := 256) (n := 128) (m := 128) (x := 415079290212989391728) (y := 1947049739551747094340)
    sum256_128 sum384_128

private theorem sum0_512 : PartialSum 0 512 2426782213389261248839 :=
  merge (a := 0) (n := 256) (m := 256) (x := 64653183624524762771) (y := 2362129029764736486068)
    sum0_256 sum256_256

private theorem sum512_8 : PartialSum 512 8 209715428654137525861 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum520_8 : PartialSum 520 8 212811100022101073965 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum512_16 : PartialSum 512 16 422526528676238599826 :=
  merge (a := 512) (n := 8) (m := 8) (x := 209715428654137525861) (y := 212811100022101073965)
    sum512_8 sum520_8

private theorem sum528_8 : PartialSum 528 8 213621494335436666117 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum536_8 : PartialSum 536 8 212485197827991294700 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum528_16 : PartialSum 528 16 426106692163427960817 :=
  merge (a := 528) (n := 8) (m := 8) (x := 213621494335436666117) (y := 212485197827991294700)
    sum528_8 sum536_8

private theorem sum512_32 : PartialSum 512 32 848633220839666560643 :=
  merge (a := 512) (n := 16) (m := 16) (x := 422526528676238599826) (y := 426106692163427960817)
    sum512_16 sum528_16

private theorem sum544_8 : PartialSum 544 8 209762939544575269258 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum552_8 : PartialSum 552 8 181640000335587811799 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum544_16 : PartialSum 544 16 391402939880163081057 :=
  merge (a := 544) (n := 8) (m := 8) (x := 209762939544575269258) (y := 181640000335587811799)
    sum544_8 sum552_8

private theorem sum560_8 : PartialSum 560 8 165331677886570678141 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum568_8 : PartialSum 568 8 169174913042366962289 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum560_16 : PartialSum 560 16 334506590928937640430 :=
  merge (a := 560) (n := 8) (m := 8) (x := 165331677886570678141) (y := 169174913042366962289)
    sum560_8 sum568_8

private theorem sum544_32 : PartialSum 544 32 725909530809100721487 :=
  merge (a := 544) (n := 16) (m := 16) (x := 391402939880163081057) (y := 334506590928937640430)
    sum544_16 sum560_16

private theorem sum512_64 : PartialSum 512 64 1574542751648767282130 :=
  merge (a := 512) (n := 32) (m := 32) (x := 848633220839666560643) (y := 725909530809100721487)
    sum512_32 sum544_32

private theorem sum576_8 : PartialSum 576 8 179970240573239629595 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum584_8 : PartialSum 584 8 200063783901526567776 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum576_16 : PartialSum 576 16 380034024474766197371 :=
  merge (a := 576) (n := 8) (m := 8) (x := 179970240573239629595) (y := 200063783901526567776)
    sum576_8 sum584_8

private theorem sum592_8 : PartialSum 592 8 232267693430549587174 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum600_8 : PartialSum 600 8 278402726101508089251 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum592_16 : PartialSum 592 16 510670419532057676425 :=
  merge (a := 592) (n := 8) (m := 8) (x := 232267693430549587174) (y := 278402726101508089251)
    sum592_8 sum600_8

private theorem sum576_32 : PartialSum 576 32 890704444006823873796 :=
  merge (a := 576) (n := 16) (m := 16) (x := 380034024474766197371) (y := 510670419532057676425)
    sum576_16 sum592_16

private theorem sum608_8 : PartialSum 608 8 339770264235119778356 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum616_8 : PartialSum 616 8 417338010624370402484 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum608_16 : PartialSum 608 16 757108274859490180840 :=
  merge (a := 608) (n := 8) (m := 8) (x := 339770264235119778356) (y := 417338010624370402484)
    sum608_8 sum616_8

private theorem sum624_8 : PartialSum 624 8 512841998932647276948 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum632_8 : PartialSum 632 8 628033020590980062340 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum624_16 : PartialSum 624 16 1140875019523627339288 :=
  merge (a := 624) (n := 8) (m := 8) (x := 512841998932647276948) (y := 628033020590980062340)
    sum624_8 sum632_8

private theorem sum608_32 : PartialSum 608 32 1897983294383117520128 :=
  merge (a := 608) (n := 16) (m := 16) (x := 757108274859490180840) (y := 1140875019523627339288)
    sum608_16 sum624_16

private theorem sum576_64 : PartialSum 576 64 2788687738389941393924 :=
  merge (a := 576) (n := 32) (m := 32) (x := 890704444006823873796) (y := 1897983294383117520128)
    sum576_32 sum608_32

private theorem sum512_128 : PartialSum 512 128 4363230490038708676054 :=
  merge (a := 512) (n := 64) (m := 64) (x := 1574542751648767282130) (y := 2788687738389941393924)
    sum512_64 sum576_64

private theorem sum640_8 : PartialSum 640 8 759321950002740153224 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum648_8 : PartialSum 648 8 900823979250274634732 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum640_16 : PartialSum 640 16 1660145929253014787956 :=
  merge (a := 640) (n := 8) (m := 8) (x := 759321950002740153224) (y := 900823979250274634732)
    sum640_8 sum648_8

private theorem sum656_8 : PartialSum 656 8 1052212227244760202244 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum664_8 : PartialSum 664 8 1213533191408126534361 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum656_16 : PartialSum 656 16 2265745418652886736605 :=
  merge (a := 656) (n := 8) (m := 8) (x := 1052212227244760202244) (y := 1213533191408126534361)
    sum656_8 sum664_8

private theorem sum640_32 : PartialSum 640 32 3925891347905901524561 :=
  merge (a := 640) (n := 16) (m := 16) (x := 1660145929253014787956) (y := 2265745418652886736605)
    sum640_16 sum656_16

private theorem sum672_8 : PartialSum 672 8 1384847745931791913991 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum680_8 : PartialSum 680 8 1566227216739297962557 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum672_16 : PartialSum 672 16 2951074962671089876548 :=
  merge (a := 672) (n := 8) (m := 8) (x := 1384847745931791913991) (y := 1566227216739297962557)
    sum672_8 sum680_8

private theorem sum688_8 : PartialSum 688 8 1757749499079678968777 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum696_8 : PartialSum 696 8 1959512341753795224829 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum688_16 : PartialSum 688 16 3717261840833474193606 :=
  merge (a := 688) (n := 8) (m := 8) (x := 1757749499079678968777) (y := 1959512341753795224829)
    sum688_8 sum696_8

private theorem sum672_32 : PartialSum 672 32 6668336803504564070154 :=
  merge (a := 672) (n := 16) (m := 16) (x := 2951074962671089876548) (y := 3717261840833474193606)
    sum672_16 sum688_16

private theorem sum640_64 : PartialSum 640 64 10594228151410465594715 :=
  merge (a := 640) (n := 32) (m := 32) (x := 3925891347905901524561) (y := 6668336803504564070154)
    sum640_32 sum672_32

private theorem sum704_8 : PartialSum 704 8 2171650293109296195201 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum712_8 : PartialSum 712 8 2394340747988610999808 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum704_16 : PartialSum 704 16 4565991041097907195009 :=
  merge (a := 704) (n := 8) (m := 8) (x := 2171650293109296195201) (y := 2394340747988610999808)
    sum704_8 sum712_8

private theorem sum720_8 : PartialSum 720 8 2627772611492883058572 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum728_8 : PartialSum 728 8 2872151309579561421859 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum720_16 : PartialSum 720 16 5499923921072444480431 :=
  merge (a := 720) (n := 8) (m := 8) (x := 2627772611492883058572) (y := 2872151309579561421859)
    sum720_8 sum728_8

private theorem sum704_32 : PartialSum 704 32 10065914962170351675440 :=
  merge (a := 704) (n := 16) (m := 16) (x := 4565991041097907195009) (y := 5499923921072444480431)
    sum704_16 sum720_16

private theorem sum736_8 : PartialSum 736 8 3127685039874434148611 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum744_8 : PartialSum 744 8 3394579292458203499881 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum736_16 : PartialSum 736 16 6522264332332637648492 :=
  merge (a := 736) (n := 8) (m := 8) (x := 3127685039874434148611) (y := 3394579292458203499881)
    sum736_8 sum744_8

private theorem sum752_8 : PartialSum 752 8 3673054942873021331456 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum760_8 : PartialSum 760 8 3963337590396557558128 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum752_16 : PartialSum 752 16 7636392533269578889584 :=
  merge (a := 752) (n := 8) (m := 8) (x := 3673054942873021331456) (y := 3963337590396557558128)
    sum752_8 sum760_8

private theorem sum736_32 : PartialSum 736 32 14158656865602216538076 :=
  merge (a := 736) (n := 16) (m := 16) (x := 6522264332332637648492) (y := 7636392533269578889584)
    sum736_16 sum752_16

private theorem sum704_64 : PartialSum 704 64 24224571827772568213516 :=
  merge (a := 704) (n := 32) (m := 32) (x := 10065914962170351675440) (y := 14158656865602216538076)
    sum704_32 sum736_32

private theorem sum640_128 : PartialSum 640 128 34818799979183033808231 :=
  merge (a := 640) (n := 64) (m := 64) (x := 10594228151410465594715) (y := 24224571827772568213516)
    sum640_64 sum704_64

private theorem sum512_256 : PartialSum 512 256 39182030469221742484285 :=
  merge (a := 512) (n := 128) (m := 128) (x := 4363230490038708676054) (y := 34818799979183033808231)
    sum512_128 sum640_128

private theorem sum768_8 : PartialSum 768 8 4265657960120749075207 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum776_8 : PartialSum 776 8 4580262897212212176137 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum768_16 : PartialSum 768 16 8845920857332961251344 :=
  merge (a := 768) (n := 8) (m := 8) (x := 4265657960120749075207) (y := 4580262897212212176137)
    sum768_8 sum776_8

private theorem sum784_8 : PartialSum 784 8 4907398503685991936310 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum792_8 : PartialSum 792 8 5247327529942014380616 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum784_16 : PartialSum 784 16 10154726033628006316926 :=
  merge (a := 784) (n := 8) (m := 8) (x := 4907398503685991936310) (y := 5247327529942014380616)
    sum784_8 sum792_8

private theorem sum768_32 : PartialSum 768 32 19000646890960967568270 :=
  merge (a := 768) (n := 16) (m := 16) (x := 8845920857332961251344) (y := 10154726033628006316926)
    sum768_16 sum784_16

private theorem sum800_8 : PartialSum 800 8 5600318804099172082698 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum808_8 : PartialSum 808 8 5966647318235036119117 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum800_16 : PartialSum 800 16 11566966122334208201815 :=
  merge (a := 800) (n := 8) (m := 8) (x := 5600318804099172082698) (y := 5966647318235036119117)
    sum800_8 sum808_8

private theorem sum816_8 : PartialSum 816 8 6346605217157839273512 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum824_8 : PartialSum 824 8 6740485116928722407202 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum816_16 : PartialSum 816 16 13087090334086561680714 :=
  merge (a := 816) (n := 8) (m := 8) (x := 6346605217157839273512) (y := 6740485116928722407202)
    sum816_8 sum824_8

private theorem sum800_32 : PartialSum 800 32 24654056456420769882529 :=
  merge (a := 800) (n := 16) (m := 16) (x := 11566966122334208201815) (y := 13087090334086561680714)
    sum800_16 sum816_16

private theorem sum768_64 : PartialSum 768 64 43654703347381737450799 :=
  merge (a := 768) (n := 32) (m := 32) (x := 19000646890960967568270) (y := 24654056456420769882529)
    sum768_32 sum800_32

private theorem sum832_8 : PartialSum 832 8 7148597909864738693217 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum840_8 : PartialSum 840 8 7571260186666050757929 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum832_16 : PartialSum 832 16 14719858096530789451146 :=
  merge (a := 832) (n := 8) (m := 8) (x := 7148597909864738693217) (y := 7571260186666050757929)
    sum832_8 sum840_8

private theorem sum848_8 : PartialSum 848 8 8008788175915953206330 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum856_8 : PartialSum 856 8 8461510123408735607480 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum848_16 : PartialSum 848 16 16470298299324688813810 :=
  merge (a := 848) (n := 8) (m := 8) (x := 8008788175915953206330) (y := 8461510123408735607480)
    sum848_8 sum856_8

private theorem sum832_32 : PartialSum 832 32 31190156395855478264956 :=
  merge (a := 832) (n := 16) (m := 16) (x := 14719858096530789451146) (y := 16470298299324688813810)
    sum832_16 sum848_16

private theorem sum864_8 : PartialSum 864 8 8929753692470446935299 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum872_8 : PartialSum 872 8 9413866176496259517401 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum864_16 : PartialSum 864 16 18343619868966706452700 :=
  merge (a := 864) (n := 8) (m := 8) (x := 8929753692470446935299) (y := 9413866176496259517401)
    sum864_8 sum872_8

private theorem sum880_8 : PartialSum 880 8 9914201442782324208676 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum888_8 : PartialSum 888 8 10431122026926606433187 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum880_16 : PartialSum 880 16 20345323469708930641863 :=
  merge (a := 880) (n := 8) (m := 8) (x := 9914201442782324208676) (y := 10431122026926606433187)
    sum880_8 sum888_8

private theorem sum864_32 : PartialSum 864 32 38688943338675637094563 :=
  merge (a := 864) (n := 16) (m := 16) (x := 18343619868966706452700) (y := 20345323469708930641863)
    sum864_16 sum880_16

private theorem sum832_64 : PartialSum 832 64 69879099734531115359519 :=
  merge (a := 832) (n := 32) (m := 32) (x := 31190156395855478264956) (y := 38688943338675637094563)
    sum832_32 sum864_32

private theorem sum768_128 : PartialSum 768 128 113533803081912852810318 :=
  merge (a := 768) (n := 64) (m := 64) (x := 43654703347381737450799) (y := 69879099734531115359519)
    sum768_64 sum832_64

private theorem sum896_8 : PartialSum 896 8 10965009199689424668967 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum904_8 : PartialSum 904 8 11516245809357318085204 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum896_16 : PartialSum 896 16 22481255009046742754171 :=
  merge (a := 896) (n := 8) (m := 8) (x := 10965009199689424668967) (y := 11516245809357318085204)
    sum896_8 sum904_8

private theorem sum912_8 : PartialSum 912 8 12085235133997368041546 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum920_8 : PartialSum 920 8 12672388041890916173822 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum912_16 : PartialSum 912 16 24757623175888284215368 :=
  merge (a := 912) (n := 8) (m := 8) (x := 12085235133997368041546) (y := 12672388041890916173822)
    sum912_8 sum920_8

private theorem sum896_32 : PartialSum 896 32 47238878184935026969539 :=
  merge (a := 896) (n := 16) (m := 16) (x := 22481255009046742754171) (y := 24757623175888284215368)
    sum896_16 sum912_16

private theorem sum928_8 : PartialSum 928 8 13278124173181207662394 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum936_8 : PartialSum 936 8 13902884138101724693717 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum928_16 : PartialSum 928 16 27181008311282932356111 :=
  merge (a := 928) (n := 8) (m := 8) (x := 13278124173181207662394) (y := 13902884138101724693717)
    sum928_8 sum936_8

private theorem sum944_8 : PartialSum 944 8 14547109746552873355303 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum952_8 : PartialSum 952 8 15211265171039394736126 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum944_16 : PartialSum 944 16 29758374917592268091429 :=
  merge (a := 944) (n := 8) (m := 8) (x := 14547109746552873355303) (y := 15211265171039394736126)
    sum944_8 sum952_8

private theorem sum928_32 : PartialSum 928 32 56939383228875200447540 :=
  merge (a := 928) (n := 16) (m := 16) (x := 27181008311282932356111) (y := 29758374917592268091429)
    sum928_16 sum944_16

private theorem sum896_64 : PartialSum 896 64 104178261413810227417079 :=
  merge (a := 896) (n := 32) (m := 32) (x := 47238878184935026969539) (y := 56939383228875200447540)
    sum896_32 sum928_32

private theorem sum960_8 : PartialSum 960 8 15895822653014491726758 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum968_8 : PartialSum 968 8 16601264046568787026323 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum960_16 : PartialSum 960 16 32497086699583278753081 :=
  merge (a := 960) (n := 8) (m := 8) (x := 15895822653014491726758) (y := 16601264046568787026323)
    sum960_8 sum968_8

private theorem sum976_8 : PartialSum 976 8 17328092967919070027117 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum984_8 : PartialSum 984 8 18076815857768836651394 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum976_16 : PartialSum 976 16 35404908825687906678511 :=
  merge (a := 976) (n := 8) (m := 8) (x := 17328092967919070027117) (y := 18076815857768836651394)
    sum976_8 sum984_8

private theorem sum960_32 : PartialSum 960 32 67901995525271185431592 :=
  merge (a := 960) (n := 16) (m := 16) (x := 32497086699583278753081) (y := 35404908825687906678511)
    sum960_16 sum976_16

private theorem sum992_8 : PartialSum 992 8 18847965917721240138394 :=
  partialSum (d := 3) (by decide +kernel)

private theorem sum1000_4 : PartialSum 1000 4 9720322164140898021614 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1004_4 : PartialSum 1004 4 9921936075189551170891 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1000_8 : PartialSum 1000 8 19642258239330449192505 :=
  merge (a := 1000) (n := 4) (m := 4) (x := 9720322164140898021614) (y := 9921936075189551170891)
    sum1000_4 sum1004_4

private theorem sum992_16 : PartialSum 992 16 38490224157051689330899 :=
  merge (a := 992) (n := 8) (m := 8) (x := 18847965917721240138394) (y := 19642258239330449192505)
    sum992_8 sum1000_8

private theorem sum1008_4 : PartialSum 1008 4 10127365228229568984098 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1012_4 : PartialSum 1012 4 10337637603641742024827 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1008_8 : PartialSum 1008 8 20465002831871311008925 :=
  merge (a := 1008) (n := 4) (m := 4) (x := 10127365228229568984098) (y := 10337637603641742024827)
    sum1008_4 sum1012_4

private theorem sum1016_4 : PartialSum 1016 4 10553120917001870178065 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1020_4 : PartialSum 1020 4 10773975270817372427030 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1016_8 : PartialSum 1016 8 21327096187819242605095 :=
  merge (a := 1016) (n := 4) (m := 4) (x := 10553120917001870178065) (y := 10773975270817372427030)
    sum1016_4 sum1020_4

private theorem sum1008_16 : PartialSum 1008 16 41792099019690553614020 :=
  merge (a := 1008) (n := 8) (m := 8) (x := 20465002831871311008925) (y := 21327096187819242605095)
    sum1008_8 sum1016_8

private theorem sum992_32 : PartialSum 992 32 80282323176742242944919 :=
  merge (a := 992) (n := 16) (m := 16) (x := 38490224157051689330899) (y := 41792099019690553614020)
    sum992_16 sum1008_16

private theorem sum960_64 : PartialSum 960 64 148184318702013428376511 :=
  merge (a := 960) (n := 32) (m := 32) (x := 67901995525271185431592) (y := 80282323176742242944919)
    sum960_32 sum992_32

private theorem sum896_128 : PartialSum 896 128 252362580115823655793590 :=
  merge (a := 896) (n := 64) (m := 64) (x := 104178261413810227417079) (y := 148184318702013428376511)
    sum896_64 sum960_64

private theorem sum768_256 : PartialSum 768 256 365896383197736508603908 :=
  merge (a := 768) (n := 128) (m := 128) (x := 113533803081912852810318) (y := 252362580115823655793590)
    sum768_128 sum896_128

private theorem sum512_512 : PartialSum 512 512 405078413666958251088193 :=
  merge (a := 512) (n := 256) (m := 256) (x := 39182030469221742484285) (y := 365896383197736508603908)
    sum512_256 sum768_256

private theorem sum0_1024 : PartialSum 0 1024 407505195880347512337032 :=
  merge (a := 0) (n := 512) (m := 512) (x := 2426782213389261248839) (y := 405078413666958251088193)
    sum0_512 sum512_512

private theorem sum1024_4 : PartialSum 1024 4 11000363474990476974039 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1028_4 : PartialSum 1028 4 11232452303721474108126 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1024_8 : PartialSum 1024 8 22232815778711951082165 :=
  merge (a := 1024) (n := 4) (m := 4) (x := 11000363474990476974039) (y := 11232452303721474108126)
    sum1024_4 sum1028_4

private theorem sum1032_4 : PartialSum 1032 4 11470415704408239229752 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1036_4 : PartialSum 1036 4 11714432373032630480447 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1032_8 : PartialSum 1032 8 23184848077440869710199 :=
  merge (a := 1032) (n := 4) (m := 4) (x := 11470415704408239229752) (y := 11714432373032630480447)
    sum1032_4 sum1036_4

private theorem sum1024_16 : PartialSum 1024 16 45417663856152820792364 :=
  merge (a := 1024) (n := 8) (m := 8) (x := 22232815778711951082165) (y := 23184848077440869710199)
    sum1024_8 sum1032_8

private theorem sum1040_4 : PartialSum 1040 4 11964647280494792689568 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1044_4 : PartialSum 1044 4 12220384354138672438615 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1040_8 : PartialSum 1040 8 24185031634633465128183 :=
  merge (a := 1040) (n := 4) (m := 4) (x := 11964647280494792689568) (y := 12220384354138672438615)
    sum1040_4 sum1044_4

private theorem sum1048_4 : PartialSum 1048 4 12479451025080836548031 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1052_4 : PartialSum 1052 4 12741232603725980254728 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1048_8 : PartialSum 1048 8 25220683628806816802759 :=
  merge (a := 1048) (n := 4) (m := 4) (x := 12479451025080836548031) (y := 12741232603725980254728)
    sum1048_4 sum1052_4

private theorem sum1040_16 : PartialSum 1040 16 49405715263440281930942 :=
  merge (a := 1040) (n := 8) (m := 8) (x := 24185031634633465128183) (y := 25220683628806816802759)
    sum1040_8 sum1048_8

private theorem sum1024_32 : PartialSum 1024 32 94823379119593102723306 :=
  merge (a := 1024) (n := 16) (m := 16) (x := 45417663856152820792364) (y := 49405715263440281930942)
    sum1024_16 sum1040_16

private theorem sum1056_4 : PartialSum 1056 4 13005786648218290134961 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1060_4 : PartialSum 1060 4 13273169541181282363928 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1056_8 : PartialSum 1056 8 26278956189399572498889 :=
  merge (a := 1056) (n := 4) (m := 4) (x := 13005786648218290134961) (y := 13273169541181282363928)
    sum1056_4 sum1060_4

private theorem sum1064_4 : PartialSum 1064 4 13543437975202279061446 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1068_4 : PartialSum 1068 4 13816648695029536140539 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1064_8 : PartialSum 1064 8 27360086670231815201985 :=
  merge (a := 1064) (n := 4) (m := 4) (x := 13543437975202279061446) (y := 13816648695029536140539)
    sum1064_4 sum1068_4

private theorem sum1056_16 : PartialSum 1056 16 53639042859631387700874 :=
  merge (a := 1056) (n := 8) (m := 8) (x := 26278956189399572498889) (y := 27360086670231815201985)
    sum1056_8 sum1064_8

private theorem sum1072_4 : PartialSum 1072 4 14092858385296359298999 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1076_4 : PartialSum 1076 4 14372123608638876950874 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1072_8 : PartialSum 1072 8 28464981993935236249873 :=
  merge (a := 1072) (n := 4) (m := 4) (x := 14092858385296359298999) (y := 14372123608638876950874)
    sum1072_4 sum1076_4

private theorem sum1080_4 : PartialSum 1080 4 14654500906624488760808 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1084_4 : PartialSum 1084 4 14940046883934371540661 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1080_8 : PartialSum 1080 8 29594547790558860301469 :=
  merge (a := 1080) (n := 4) (m := 4) (x := 14654500906624488760808) (y := 14940046883934371540661)
    sum1080_4 sum1084_4

private theorem sum1072_16 : PartialSum 1072 16 58059529784494096551342 :=
  merge (a := 1072) (n := 8) (m := 8) (x := 28464981993935236249873) (y := 29594547790558860301469)
    sum1072_8 sum1080_8

private theorem sum1056_32 : PartialSum 1056 32 111698572644125484252216 :=
  merge (a := 1056) (n := 16) (m := 16) (x := 53639042859631387700874) (y := 58059529784494096551342)
    sum1056_16 sum1072_16

private theorem sum1024_64 : PartialSum 1024 64 206521951763718586975522 :=
  merge (a := 1024) (n := 32) (m := 32) (x := 94823379119593102723306) (y := 111698572644125484252216)
    sum1024_32 sum1056_32

private theorem sum1088_4 : PartialSum 1088 4 15228817631149343273462 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1092_4 : PartialSum 1092 4 15520868933418549124951 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1088_8 : PartialSum 1088 8 30749686564567892398413 :=
  merge (a := 1088) (n := 4) (m := 4) (x := 15228817631149343273462) (y := 15520868933418549124951)
    sum1088_4 sum1092_4

private theorem sum1096_4 : PartialSum 1096 4 15816256329388266367664 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1100_4 : PartialSum 1100 4 16115035039532651560608 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1096_8 : PartialSum 1096 8 31931291368920917928272 :=
  merge (a := 1096) (n := 4) (m := 4) (x := 15816256329388266367664) (y := 16115035039532651560608)
    sum1096_4 sum1100_4

private theorem sum1088_16 : PartialSum 1088 16 62680977933488810326685 :=
  merge (a := 1088) (n := 8) (m := 8) (x := 30749686564567892398413) (y := 31931291368920917928272)
    sum1088_8 sum1096_8

private theorem sum1104_4 : PartialSum 1104 4 16417259293699375457574 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1108_4 : PartialSum 1108 4 16722975166887146892365 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1104_8 : PartialSum 1104 8 33140234460586522349939 :=
  merge (a := 1104) (n := 4) (m := 4) (x := 16417259293699375457574) (y := 16722975166887146892365)
    sum1104_4 sum1108_4

private theorem sum1112_4 : PartialSum 1112 4 17031427597268796455989 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1116_4 : PartialSum 1116 4 17341319986135075687325 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1112_8 : PartialSum 1112 8 34372747583403872143314 :=
  merge (a := 1112) (n := 4) (m := 4) (x := 17031427597268796455989) (y := 17341319986135075687325)
    sum1112_4 sum1116_4

private theorem sum1104_16 : PartialSum 1104 16 67512982043990394493253 :=
  merge (a := 1104) (n := 8) (m := 8) (x := 33140234460586522349939) (y := 34372747583403872143314)
    sum1104_8 sum1112_8

private theorem sum1088_32 : PartialSum 1088 32 130193959977479204819938 :=
  merge (a := 1088) (n := 16) (m := 16) (x := 62680977933488810326685) (y := 67512982043990394493253)
    sum1088_16 sum1104_16

private theorem sum1120_4 : PartialSum 1120 4 17652616363564003509532 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1124_4 : PartialSum 1124 4 17965398412208669201051 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1120_8 : PartialSum 1120 8 35618014775772672710583 :=
  merge (a := 1120) (n := 4) (m := 4) (x := 17652616363564003509532) (y := 17965398412208669201051)
    sum1120_4 sum1124_4

private theorem sum1128_4 : PartialSum 1128 4 18279741854494390463812 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1132_4 : PartialSum 1132 4 18595721829194093841104 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1128_8 : PartialSum 1128 8 36875463683688484304916 :=
  merge (a := 1128) (n := 4) (m := 4) (x := 18279741854494390463812) (y := 18595721829194093841104)
    sum1128_4 sum1132_4

private theorem sum1120_16 : PartialSum 1120 16 72493478459461157015499 :=
  merge (a := 1120) (n := 8) (m := 8) (x := 35618014775772672710583) (y := 36875463683688484304916)
    sum1120_8 sum1128_8

private theorem sum1136_4 : PartialSum 1136 4 18913413285706984694299 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1140_4 : PartialSum 1140 4 19232890881906193225864 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1136_8 : PartialSum 1136 8 38146304167613177920163 :=
  merge (a := 1136) (n := 4) (m := 4) (x := 18913413285706984694299) (y := 19232890881906193225864)
    sum1136_4 sum1140_4

private theorem sum1144_4 : PartialSum 1144 4 19554228793425344472575 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1148_4 : PartialSum 1148 4 19877500392733900511029 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1144_8 : PartialSum 1144 8 39431729186159244983604 :=
  merge (a := 1144) (n := 4) (m := 4) (x := 19554228793425344472575) (y := 19877500392733900511029)
    sum1144_4 sum1148_4

private theorem sum1136_16 : PartialSum 1136 16 77578033353772422903767 :=
  merge (a := 1136) (n := 8) (m := 8) (x := 38146304167613177920163) (y := 39431729186159244983604)
    sum1136_8 sum1144_8

private theorem sum1120_32 : PartialSum 1120 32 150071511813233579919266 :=
  merge (a := 1120) (n := 16) (m := 16) (x := 72493478459461157015499) (y := 77578033353772422903767)
    sum1120_16 sum1136_16

private theorem sum1088_64 : PartialSum 1088 64 280265471790712784739204 :=
  merge (a := 1088) (n := 32) (m := 32) (x := 130193959977479204819938) (y := 150071511813233579919266)
    sum1088_32 sum1120_32

private theorem sum1024_128 : PartialSum 1024 128 486787423554431371714726 :=
  merge (a := 1024) (n := 64) (m := 64) (x := 206521951763718586975522) (y := 280265471790712784739204)
    sum1024_64 sum1088_64

private theorem sum1152_4 : PartialSum 1152 4 20202778286434443256185 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1156_4 : PartialSum 1156 4 20530134663089937660127 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1152_8 : PartialSum 1152 8 40732912949524380916312 :=
  merge (a := 1152) (n := 4) (m := 4) (x := 20202778286434443256185) (y := 20530134663089937660127)
    sum1152_4 sum1156_4

private theorem sum1160_4 : PartialSum 1160 4 20859640395967169382291 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1164_4 : PartialSum 1164 4 21191365391370792691250 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1160_8 : PartialSum 1160 8 42051005787337962073541 :=
  merge (a := 1160) (n := 4) (m := 4) (x := 20859640395967169382291) (y := 21191365391370792691250)
    sum1160_4 sum1164_4

private theorem sum1152_16 : PartialSum 1152 16 82783918736862342989853 :=
  merge (a := 1152) (n := 8) (m := 8) (x := 40732912949524380916312) (y := 42051005787337962073541)
    sum1152_8 sum1160_8

private theorem sum1168_4 : PartialSum 1168 4 21525378382086809899415 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1172_4 : PartialSum 1172 4 21861746752096070335111 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1168_8 : PartialSum 1168 8 43387125134182880234526 :=
  merge (a := 1168) (n := 4) (m := 4) (x := 21525378382086809899415) (y := 21861746752096070335111)
    sum1168_4 sum1172_4

private theorem sum1176_4 : PartialSum 1176 4 22200536134567756681165 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1180_4 : PartialSum 1180 4 22541691313059907300958 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1176_8 : PartialSum 1176 8 44742227447627663982123 :=
  merge (a := 1176) (n := 4) (m := 4) (x := 22200536134567756681165) (y := 22541691313059907300958)
    sum1176_4 sum1180_4

private theorem sum1168_16 : PartialSum 1168 16 88129352581810544216649 :=
  merge (a := 1168) (n := 8) (m := 8) (x := 43387125134182880234526) (y := 44742227447627663982123)
    sum1168_8 sum1176_8

private theorem sum1152_32 : PartialSum 1152 32 170913271318672887206502 :=
  merge (a := 1152) (n := 16) (m := 16) (x := 82783918736862342989853) (y := 88129352581810544216649)
    sum1152_16 sum1168_16

private theorem sum1184_4 : PartialSum 1184 4 22885216348583591896433 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1188_4 : PartialSum 1188 4 23231364630443914417349 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1184_8 : PartialSum 1184 8 46116580979027506313782 :=
  merge (a := 1184) (n := 4) (m := 4) (x := 22885216348583591896433) (y := 23231364630443914417349)
    sum1184_4 sum1188_4

private theorem sum1192_4 : PartialSum 1192 4 23582571805735286757139 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1196_4 : PartialSum 1196 4 23944042530592253230902 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1192_8 : PartialSum 1192 8 47526614336327539988041 :=
  merge (a := 1192) (n := 4) (m := 4) (x := 23582571805735286757139) (y := 23944042530592253230902)
    sum1192_4 sum1196_4

private theorem sum1184_16 : PartialSum 1184 16 93643195315355046301823 :=
  merge (a := 1184) (n := 8) (m := 8) (x := 46116580979027506313782) (y := 47526614336327539988041)
    sum1184_8 sum1192_8

private theorem sum1200_4 : PartialSum 1200 4 24316618019895751057231 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1204_4 : PartialSum 1204 4 24700583250678249048387 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1200_8 : PartialSum 1200 8 49017201270574000105618 :=
  merge (a := 1200) (n := 4) (m := 4) (x := 24316618019895751057231) (y := 24700583250678249048387)
    sum1200_4 sum1204_4

private theorem sum1208_4 : PartialSum 1208 4 25096230259037347208634 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1212_4 : PartialSum 1212 4 25503851910492601231682 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1208_8 : PartialSum 1208 8 50600082169529948440316 :=
  merge (a := 1208) (n := 4) (m := 4) (x := 25096230259037347208634) (y := 25503851910492601231682)
    sum1208_4 sum1212_4

private theorem sum1200_16 : PartialSum 1200 16 99617283440103948545934 :=
  merge (a := 1200) (n := 8) (m := 8) (x := 49017201270574000105618) (y := 50600082169529948440316)
    sum1200_8 sum1208_8

private theorem sum1184_32 : PartialSum 1184 32 193260478755458994847757 :=
  merge (a := 1184) (n := 16) (m := 16) (x := 93643195315355046301823) (y := 99617283440103948545934)
    sum1184_16 sum1200_16

private theorem sum1152_64 : PartialSum 1152 64 364173750074131882054259 :=
  merge (a := 1152) (n := 32) (m := 32) (x := 170913271318672887206502) (y := 193260478755458994847757)
    sum1152_32 sum1184_32

private theorem sum1216_4 : PartialSum 1216 4 25923754712520011631543 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1220_4 : PartialSum 1220 4 26356240624637719597230 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1216_8 : PartialSum 1216 8 52279995337157731228773 :=
  merge (a := 1216) (n := 4) (m := 4) (x := 25923754712520011631543) (y := 26356240624637719597230)
    sum1216_4 sum1220_4

private theorem sum1224_4 : PartialSum 1224 4 26816055856551133635393 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1228_4 : PartialSum 1228 4 27347072697649252374978 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1224_8 : PartialSum 1224 8 54163128554200386010371 :=
  merge (a := 1224) (n := 4) (m := 4) (x := 26816055856551133635393) (y := 27347072697649252374978)
    sum1224_4 sum1228_4

private theorem sum1216_16 : PartialSum 1216 16 106443123891358117239144 :=
  merge (a := 1216) (n := 8) (m := 8) (x := 52279995337157731228773) (y := 54163128554200386010371)
    sum1216_8 sum1224_8

private theorem sum1232_4 : PartialSum 1232 4 27894771323981823368069 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1236_4 : PartialSum 1236 4 28454425195285465592885 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1232_8 : PartialSum 1232 8 56349196519267288960954 :=
  merge (a := 1232) (n := 4) (m := 4) (x := 27894771323981823368069) (y := 28454425195285465592885)
    sum1232_4 sum1236_4

private theorem sum1240_4 : PartialSum 1240 4 29026299481042302999909 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1244_4 : PartialSum 1244 4 29610669172900095027356 :=
  partialSum (d := 2) (by decide +kernel)

private theorem sum1240_8 : PartialSum 1240 8 58636968653942398027265 :=
  merge (a := 1240) (n := 4) (m := 4) (x := 29026299481042302999909) (y := 29610669172900095027356)
    sum1240_4 sum1244_4

private theorem sum1232_16 : PartialSum 1232 16 114986165173209686988219 :=
  merge (a := 1232) (n := 8) (m := 8) (x := 56349196519267288960954) (y := 58636968653942398027265)
    sum1232_8 sum1240_8

private theorem sum1216_32 : PartialSum 1216 32 221429289064567804227363 :=
  merge (a := 1216) (n := 16) (m := 16) (x := 106443123891358117239144) (y := 114986165173209686988219)
    sum1216_16 sum1232_16

private theorem sum1248_2 : PartialSum 1248 2 15028453990113672759240 :=
  partialSum (d := 1) (by decide +kernel)

private theorem sum1216_34 : PartialSum 1216 34 236457743054681476986603 :=
  merge (a := 1216) (n := 32) (m := 2) (x := 221429289064567804227363) (y := 15028453990113672759240)
    sum1216_32 sum1248_2

private theorem sum1152_98 : PartialSum 1152 98 600631493128813359040862 :=
  merge (a := 1152) (n := 64) (m := 34) (x := 364173750074131882054259) (y := 236457743054681476986603)
    sum1152_64 sum1216_34

private theorem sum1024_226 : PartialSum 1024 226 1087418916683244730755588 :=
  merge (a := 1024) (n := 128) (m := 98) (x := 486787423554431371714726) (y := 600631493128813359040862)
    sum1024_128 sum1152_98

private theorem sum0_1250 : PartialSum 0 1250 1494924112563592243092620 :=
  merge (a := 0) (n := 1024) (m := 226) (x := 407505195880347512337032) (y := 1087418916683244730755588)
    sum0_1024 sum1024_226

theorem value_total : (∑ i ∈ Finset.range 1250, value i) = 1494924112563592243092620 := by
  simpa only [PartialSum, zero_add] using sum0_1250

end LargeFactors.Projection.Numerical.Var
