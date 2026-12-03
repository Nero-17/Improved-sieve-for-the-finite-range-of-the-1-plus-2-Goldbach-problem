import ChenSections.SharedWindowsSievePack0
import ChenSections.SharedWindowsSievePack1
import ChenSections.SharedWindowsSievePack2
import ChenSections.SharedWindowsSievePack3
import ChenSections.SharedWindowsSievePack4
import ChenSections.SharedWindowsSievePack5
import ChenSections.SharedWindowsSievePack6
import ChenSections.SharedWindowsSievePack7

namespace ChenSections.WindowSieve

private theorem first_budget_56_61 : mass 56 61 ≤ 16949152543 :=
  append (by decide) (by decide) cell_56_59 cell_59_61

private theorem first_budget_63_67 : mass 63 67 ≤ 0 :=
  append (by decide) (by decide) cell_63_65 cell_65_67

private theorem first_budget_61_67 : mass 61 67 ≤ 16393442623 :=
  append (by decide) (by decide) cell_61_63 first_budget_63_67

private theorem first_budget_56_67 : mass 56 67 ≤ 33342595166 :=
  append (by decide) (by decide) first_budget_56_61 first_budget_61_67

private theorem first_budget_67_72 : mass 67 72 ≤ 29009880178 :=
  append (by decide) (by decide) cell_67_69 cell_69_72

private theorem first_budget_74_79 : mass 74 79 ≤ 0 :=
  append (by decide) (by decide) cell_74_76 cell_76_79

private theorem first_budget_72_79 : mass 72 79 ≤ 13698630137 :=
  append (by decide) (by decide) cell_72_74 first_budget_74_79

private theorem first_budget_67_79 : mass 67 79 ≤ 42708510315 :=
  append (by decide) (by decide) first_budget_67_72 first_budget_72_79

private theorem first_budget_56_79 : mass 56 79 ≤ 76051105481 :=
  append (by decide) (by decide) first_budget_56_67 first_budget_67_79

private theorem first_budget_79_84 : mass 79 84 ≤ 24706420621 :=
  append (by decide) (by decide) cell_79_81 cell_81_84

private theorem first_budget_86_92 : mass 86 92 ≤ 11235955057 :=
  append (by decide) (by decide) cell_86_89 cell_89_92

private theorem first_budget_84_92 : mass 84 92 ≤ 11235955057 :=
  append (by decide) (by decide) cell_84_86 first_budget_86_92

private theorem first_budget_79_92 : mass 79 92 ≤ 35942375678 :=
  append (by decide) (by decide) first_budget_79_84 first_budget_84_92

private theorem first_budget_92_98 : mass 92 98 ≤ 10309278351 :=
  append (by decide) (by decide) cell_92_95 cell_95_98

private theorem first_budget_101_107 : mass 101 107 ≤ 19609727965 :=
  append (by decide) (by decide) cell_101_104 cell_104_107

private theorem first_budget_98_107 : mass 98 107 ≤ 19609727965 :=
  append (by decide) (by decide) cell_98_101 first_budget_101_107

private theorem first_budget_92_107 : mass 92 107 ≤ 29919006316 :=
  append (by decide) (by decide) first_budget_92_98 first_budget_98_107

private theorem first_budget_79_107 : mass 79 107 ≤ 65861381994 :=
  append (by decide) (by decide) first_budget_79_92 first_budget_92_107

private theorem first_budget_56_107 : mass 56 107 ≤ 141912487475 :=
  append (by decide) (by decide) first_budget_56_79 first_budget_79_107

private theorem first_budget_107_114 : mass 107 114 ≤ 27369663843 :=
  append (by decide) (by decide) cell_107_111 cell_111_114

private theorem first_budget_118_126 : mass 118 126 ≤ 0 :=
  append (by decide) (by decide) cell_118_122 cell_122_126

private theorem first_budget_114_126 : mass 114 126 ≤ 0 :=
  append (by decide) (by decide) cell_114_118 first_budget_118_126

private theorem first_budget_107_126 : mass 107 126 ≤ 27369663843 :=
  append (by decide) (by decide) first_budget_107_114 first_budget_114_126

private theorem first_budget_126_134 : mass 126 134 ≤ 15507603536 :=
  append (by decide) (by decide) cell_126_129 cell_129_134

private theorem first_budget_138_147 : mass 138 147 ≤ 7194244605 :=
  append (by decide) (by decide) cell_138_142 cell_142_147

private theorem first_budget_134_147 : mass 134 147 ≤ 14493514678 :=
  append (by decide) (by decide) cell_134_138 first_budget_138_147

private theorem first_budget_126_147 : mass 126 147 ≤ 30001118214 :=
  append (by decide) (by decide) first_budget_126_134 first_budget_134_147

private theorem first_budget_107_147 : mass 107 147 ≤ 57370782057 :=
  append (by decide) (by decide) first_budget_107_126 first_budget_126_147

private theorem first_budget_147_156 : mass 147 156 ≤ 13333925953 :=
  append (by decide) (by decide) cell_147_151 cell_151_156

private theorem first_budget_161_171 : mass 161 171 ≤ 12122993279 :=
  append (by decide) (by decide) cell_161_166 cell_166_171

private theorem first_budget_156_171 : mass 156 171 ≤ 18492420031 :=
  append (by decide) (by decide) cell_156_161 first_budget_161_171

private theorem first_budget_147_171 : mass 147 171 ≤ 31826345984 :=
  append (by decide) (by decide) first_budget_147_156 first_budget_156_171

private theorem first_budget_171_182 : mass 171 182 ≤ 16891800879 :=
  append (by decide) (by decide) cell_171_177 cell_177_182

private theorem first_budget_188_200 : mass 188 200 ≤ 20518217007 :=
  append (by decide) (by decide) cell_188_194 cell_194_200

private theorem first_budget_182_200 : mass 182 200 ≤ 20518217007 :=
  append (by decide) (by decide) cell_182_188 first_budget_188_200

private theorem first_budget_171_200 : mass 171 200 ≤ 37410017886 :=
  append (by decide) (by decide) first_budget_171_182 first_budget_182_200

private theorem first_budget_147_200 : mass 147 200 ≤ 69236363870 :=
  append (by decide) (by decide) first_budget_147_171 first_budget_171_200

private theorem first_budget_107_200 : mass 107 200 ≤ 126607145927 :=
  append (by decide) (by decide) first_budget_107_147 first_budget_147_200

private theorem first_budget_56_200 : mass 56 200 ≤ 268519633402 :=
  append (by decide) (by decide) first_budget_56_107 first_budget_107_200

private theorem first_budget_200_213 : mass 200 213 ≤ 4739336493 :=
  append (by decide) (by decide) cell_200_207 cell_207_213

private theorem first_budget_220_234 : mass 220 234 ≤ 17548248999 :=
  append (by decide) (by decide) cell_220_227 cell_227_234

private theorem first_budget_213_234 : mass 213 234 ≤ 17548248999 :=
  append (by decide) (by decide) cell_213_220 first_budget_220_234

private theorem first_budget_200_234 : mass 200 234 ≤ 22287585492 :=
  append (by decide) (by decide) first_budget_200_213 first_budget_213_234

private theorem first_budget_234_249 : mass 234 249 ≤ 8333478013 :=
  append (by decide) (by decide) cell_234_242 cell_242_249

private theorem first_budget_257_274 : mass 257 274 ≤ 15100840973 :=
  append (by decide) (by decide) cell_257_265 cell_265_274

private theorem first_budget_249_274 : mass 249 274 ≤ 19084904719 :=
  append (by decide) (by decide) cell_249_257 first_budget_257_274

private theorem first_budget_234_274 : mass 234 274 ≤ 27418382732 :=
  append (by decide) (by decide) first_budget_234_249 first_budget_249_274

private theorem first_budget_200_274 : mass 200 274 ≤ 49705968224 :=
  append (by decide) (by decide) first_budget_200_234 first_budget_234_274

private theorem first_budget_274_291 : mass 274 291 ≤ 10702396071 :=
  append (by decide) (by decide) cell_274_282 cell_282_291

private theorem first_budget_301_320 : mass 301 320 ≤ 12822225387 :=
  append (by decide) (by decide) cell_301_310 cell_310_320

private theorem first_budget_291_320 : mass 291 320 ≤ 16235194671 :=
  append (by decide) (by decide) cell_291_301 first_budget_301_320

private theorem first_budget_274_320 : mass 274 320 ≤ 26937590742 :=
  append (by decide) (by decide) first_budget_274_291 first_budget_291_320

private theorem first_budget_320_341 : mass 320 341 ≤ 5988507088 :=
  append (by decide) (by decide) cell_320_330 cell_330_341

private theorem first_budget_352_374 : mass 352 374 ≤ 11024137300 :=
  append (by decide) (by decide) cell_352_363 cell_363_374

private theorem first_budget_341_374 : mass 341 374 ≤ 16771311194 :=
  append (by decide) (by decide) cell_341_352 first_budget_352_374

private theorem first_budget_320_374 : mass 320 374 ≤ 22759818282 :=
  append (by decide) (by decide) first_budget_320_341 first_budget_341_374

private theorem first_budget_274_374 : mass 274 374 ≤ 49697409024 :=
  append (by decide) (by decide) first_budget_274_320 first_budget_320_374

private theorem first_budget_200_374 : mass 200 374 ≤ 99403377248 :=
  append (by decide) (by decide) first_budget_200_274 first_budget_274_374

private theorem first_budget_374_398 : mass 374 398 ≤ 10339074262 :=
  append (by decide) (by decide) cell_374_386 cell_386_398

private theorem first_budget_411_437 : mass 411 437 ≤ 9391586196 :=
  append (by decide) (by decide) cell_411_424 cell_424_437

private theorem first_budget_398_437 : mass 398 437 ≤ 14330339559 :=
  append (by decide) (by decide) cell_398_411 first_budget_411_437

private theorem first_budget_374_437 : mass 374 437 ≤ 24669413821 :=
  append (by decide) (by decide) first_budget_374_398 first_budget_398_437

private theorem first_budget_437_466 : mass 437 466 ≤ 13279620585 :=
  append (by decide) (by decide) cell_437_451 cell_451_466

private theorem first_budget_480_511 : mass 480 511 ≤ 10046764100 :=
  append (by decide) (by decide) cell_480_496 cell_496_511

private theorem first_budget_466_511 : mass 466 511 ≤ 14275774397 :=
  append (by decide) (by decide) cell_466_480 first_budget_480_511

private theorem first_budget_437_511 : mass 437 511 ≤ 27555394982 :=
  append (by decide) (by decide) first_budget_437_466 first_budget_466_511

private theorem first_budget_374_511 : mass 374 511 ≤ 52224808803 :=
  append (by decide) (by decide) first_budget_374_437 first_budget_437_511

private theorem first_budget_511_544 : mass 511 544 ≤ 5679860523 :=
  append (by decide) (by decide) cell_511_528 cell_528_544

private theorem first_budget_562_598 : mass 562 598 ≤ 10408002074 :=
  append (by decide) (by decide) cell_562_580 cell_580_598

private theorem first_budget_544_598 : mass 544 598 ≤ 14031487776 :=
  append (by decide) (by decide) cell_544_562 first_budget_562_598

private theorem first_budget_511_598 : mass 511 598 ≤ 19711348299 :=
  append (by decide) (by decide) first_budget_511_544 first_budget_544_598

private theorem first_budget_598_637 : mass 598 637 ≤ 11433150905 :=
  append (by decide) (by decide) cell_598_617 cell_617_637

private theorem first_budget_657_699 : mass 657 699 ≤ 8904605812 :=
  append (by decide) (by decide) cell_657_678 cell_678_699

private theorem first_budget_637_699 : mass 637 699 ≤ 15096866793 :=
  append (by decide) (by decide) cell_637_657 first_budget_657_699

private theorem first_budget_598_699 : mass 598 699 ≤ 26530017698 :=
  append (by decide) (by decide) first_budget_598_637 first_budget_637_699

private theorem first_budget_511_699 : mass 511 699 ≤ 46241365997 :=
  append (by decide) (by decide) first_budget_511_598 first_budget_598_699

private theorem first_budget_374_699 : mass 374 699 ≤ 98466174800 :=
  append (by decide) (by decide) first_budget_374_511 first_budget_511_699

private theorem first_budget_200_699 : mass 200 699 ≤ 197869552048 :=
  append (by decide) (by decide) first_budget_200_374 first_budget_374_699

private theorem first_budget_56_699 : mass 56 699 ≤ 466389185450 :=
  append (by decide) (by decide) first_budget_56_200 first_budget_200_699

private theorem first_budget_699_744 : mass 699 744 ≤ 9666638639 :=
  append (by decide) (by decide) cell_699_721 cell_721_744

private theorem first_budget_768_817 : mass 768 817 ≤ 7588543922 :=
  append (by decide) (by decide) cell_768_792 cell_792_817

private theorem first_budget_744_817 : mass 744 817 ≤ 11555166256 :=
  append (by decide) (by decide) cell_744_768 first_budget_768_817

private theorem first_budget_699_817 : mass 699 817 ≤ 21221804895 :=
  append (by decide) (by decide) first_budget_699_744 first_budget_744_817

private theorem first_budget_817_870 : mass 817 870 ≤ 10702538194 :=
  append (by decide) (by decide) cell_817_843 cell_843_870

private theorem first_budget_898_956 : mass 898 956 ≤ 8600015492 :=
  append (by decide) (by decide) cell_898_926 cell_926_956

private theorem first_budget_870_956 : mass 870 956 ≤ 13135238676 :=
  append (by decide) (by decide) cell_870_898 first_budget_898_956

private theorem first_budget_817_956 : mass 817 956 ≤ 23837776870 :=
  append (by decide) (by decide) first_budget_817_870 first_budget_870_956

private theorem first_budget_699_956 : mass 699 956 ≤ 45059581765 :=
  append (by decide) (by decide) first_budget_699_817 first_budget_817_956

private theorem first_budget_956_1017 : mass 956 1017 ≤ 8095165608 :=
  append (by decide) (by decide) cell_956_986 cell_986_1017

private theorem first_budget_1050_1117 : mass 1050 1117 ≤ 9241544494 :=
  append (by decide) (by decide) cell_1050_1083 cell_1083_1117

private theorem first_budget_1017_1117 : mass 1017 1117 ≤ 15056069765 :=
  append (by decide) (by decide) cell_1017_1050 first_budget_1050_1117

private theorem first_budget_956_1117 : mass 956 1117 ≤ 23151235373 :=
  append (by decide) (by decide) first_budget_956_1017 first_budget_1017_1117

private theorem first_budget_1117_1190 : mass 1117 1190 ≤ 7810595340 :=
  append (by decide) (by decide) cell_1117_1153 cell_1153_1190

private theorem first_budget_1227_1307 : mass 1227 1307 ≤ 10231213648 :=
  append (by decide) (by decide) cell_1227_1266 cell_1266_1307

private theorem first_budget_1190_1307 : mass 1190 1307 ≤ 14365832569 :=
  append (by decide) (by decide) cell_1190_1227 first_budget_1227_1307

private theorem first_budget_1117_1307 : mass 1117 1307 ≤ 22176427909 :=
  append (by decide) (by decide) first_budget_1117_1190 first_budget_1190_1307

private theorem first_budget_956_1307 : mass 956 1307 ≤ 45327663282 :=
  append (by decide) (by decide) first_budget_956_1117 first_budget_1117_1307

private theorem first_budget_699_1307 : mass 699 1307 ≤ 90387245047 :=
  append (by decide) (by decide) first_budget_699_956 first_budget_956_1307

private theorem first_budget_1307_1391 : mass 1307 1391 ≤ 5952570667 :=
  append (by decide) (by decide) cell_1307_1348 cell_1348_1391

private theorem first_budget_1435_1528 : mass 1435 1528 ≤ 9477564645 :=
  append (by decide) (by decide) cell_1435_1481 cell_1481_1528

private theorem first_budget_1391_1528 : mass 1391 1528 ≤ 13703222444 :=
  append (by decide) (by decide) cell_1391_1435 first_budget_1435_1528

private theorem first_budget_1307_1528 : mass 1307 1528 ≤ 19655793111 :=
  append (by decide) (by decide) first_budget_1307_1391 first_budget_1391_1528

private theorem first_budget_1528_1626 : mass 1528 1626 ≤ 10121005564 :=
  append (by decide) (by decide) cell_1528_1576 cell_1576_1626

private theorem first_budget_1678_1786 : mass 1678 1786 ≤ 7501482871 :=
  append (by decide) (by decide) cell_1678_1731 cell_1731_1786

private theorem first_budget_1626_1786 : mass 1626 1786 ≤ 11130848983 :=
  append (by decide) (by decide) cell_1626_1678 first_budget_1678_1786

private theorem first_budget_1528_1786 : mass 1528 1786 ≤ 21251854547 :=
  append (by decide) (by decide) first_budget_1528_1626 first_budget_1626_1786

private theorem first_budget_1307_1786 : mass 1307 1786 ≤ 40907647658 :=
  append (by decide) (by decide) first_budget_1307_1528 first_budget_1528_1786

private theorem first_budget_1786_1902 : mass 1786 1902 ≤ 8123834410 :=
  append (by decide) (by decide) cell_1786_1843 cell_1843_1902

private theorem first_budget_1962_2089 : mass 1962 2089 ≤ 8882028774 :=
  append (by decide) (by decide) cell_1962_2024 cell_2024_2089

private theorem first_budget_1902_2089 : mass 1902 2089 ≤ 11989990039 :=
  append (by decide) (by decide) cell_1902_1962 first_budget_1962_2089

private theorem first_budget_1786_2089 : mass 1786 2089 ≤ 20113824449 :=
  append (by decide) (by decide) first_budget_1786_1902 first_budget_1902_2089

private theorem first_budget_2089_2224 : mass 2089 2224 ≤ 7438001447 :=
  append (by decide) (by decide) cell_2089_2155 cell_2155_2224

private theorem first_budget_2294_2442 : mass 2294 2442 ≤ 8856805093 :=
  append (by decide) (by decide) cell_2294_2367 cell_2367_2442

private theorem first_budget_2224_2442 : mass 2224 2442 ≤ 13274088548 :=
  append (by decide) (by decide) cell_2224_2294 first_budget_2294_2442

private theorem first_budget_2089_2442 : mass 2089 2442 ≤ 20712089995 :=
  append (by decide) (by decide) first_budget_2089_2224 first_budget_2224_2442

private theorem first_budget_1786_2442 : mass 1786 2442 ≤ 40825914444 :=
  append (by decide) (by decide) first_budget_1786_2089 first_budget_2089_2442

private theorem first_budget_1307_2442 : mass 1307 2442 ≤ 81733562102 :=
  append (by decide) (by decide) first_budget_1307_1786 first_budget_1786_2442

private theorem first_budget_699_2442 : mass 699 2442 ≤ 172120807149 :=
  append (by decide) (by decide) first_budget_699_1307 first_budget_1307_2442

private theorem first_budget_2442_2600 : mass 2442 2600 ≤ 6341895907 :=
  append (by decide) (by decide) cell_2442_2520 cell_2520_2600

private theorem first_budget_2683_2856 : mass 2683 2856 ≤ 9430053196 :=
  append (by decide) (by decide) cell_2683_2768 cell_2768_2856

private theorem first_budget_2600_2856 : mass 2600 2856 ≤ 13210479581 :=
  append (by decide) (by decide) cell_2600_2683 first_budget_2683_2856

private theorem first_budget_2442_2856 : mass 2442 2856 ≤ 19552375488 :=
  append (by decide) (by decide) first_budget_2442_2600 first_budget_2600_2856

private theorem first_budget_2856_3040 : mass 2856 3040 ≤ 7129205090 :=
  append (by decide) (by decide) cell_2856_2947 cell_2947_3040

private theorem first_budget_3137_3339 : mass 3137 3339 ≤ 7710319374 :=
  append (by decide) (by decide) cell_3137_3236 cell_3236_3339

private theorem first_budget_3040_3339 : mass 3040 3339 ≤ 10955419165 :=
  append (by decide) (by decide) cell_3040_3137 first_budget_3137_3339

private theorem first_budget_2856_3339 : mass 2856 3339 ≤ 18084624255 :=
  append (by decide) (by decide) first_budget_2856_3040 first_budget_3040_3339

private theorem first_budget_2442_3339 : mass 2442 3339 ≤ 37636999743 :=
  append (by decide) (by decide) first_budget_2442_2856 first_budget_2856_3339

private theorem first_budget_3339_3555 : mass 3339 3555 ≤ 7825885049 :=
  append (by decide) (by decide) cell_3339_3445 cell_3445_3555

private theorem first_budget_3668_3905 : mass 3668 3905 ≤ 7416570887 :=
  append (by decide) (by decide) cell_3668_3784 cell_3784_3905

private theorem first_budget_3555_3905 : mass 3555 3905 ≤ 11300043811 :=
  append (by decide) (by decide) cell_3555_3668 first_budget_3668_3905

private theorem first_budget_3339_3905 : mass 3339 3905 ≤ 19125928860 :=
  append (by decide) (by decide) first_budget_3339_3555 first_budget_3555_3905

private theorem first_budget_3905_4157 : mass 3905 4157 ≤ 7955804899 :=
  append (by decide) (by decide) cell_3905_4029 cell_4029_4157

private theorem first_budget_4289_4566 : mass 4289 4566 ≤ 6767784392 :=
  append (by decide) (by decide) cell_4289_4425 cell_4425_4566

private theorem first_budget_4157_4566 : mass 4157 4566 ≤ 10788408198 :=
  append (by decide) (by decide) cell_4157_4289 first_budget_4289_4566

private theorem first_budget_3905_4566 : mass 3905 4566 ≤ 18744213097 :=
  append (by decide) (by decide) first_budget_3905_4157 first_budget_4157_4566

private theorem first_budget_3339_4566 : mass 3339 4566 ≤ 37870141957 :=
  append (by decide) (by decide) first_budget_3339_3905 first_budget_3905_4566

private theorem first_budget_2442_4566 : mass 2442 4566 ≤ 75507141700 :=
  append (by decide) (by decide) first_budget_2442_3339 first_budget_3339_4566

private theorem first_budget_4566_4860 : mass 4566 4860 ≤ 6806932136 :=
  append (by decide) (by decide) cell_4566_4711 cell_4711_4860

private theorem first_budget_5015_5339 : mass 5015 5339 ≤ 6571202868 :=
  append (by decide) (by decide) cell_5015_5174 cell_5174_5339

private theorem first_budget_4860_5339 : mass 4860 5339 ≤ 11020434597 :=
  append (by decide) (by decide) cell_4860_5015 first_budget_5015_5339

private theorem first_budget_4566_5339 : mass 4566 5339 ≤ 17827366733 :=
  append (by decide) (by decide) first_budget_4566_4860 first_budget_4860_5339

private theorem first_budget_5339_5683 : mass 5339 5683 ≤ 7443354071 :=
  append (by decide) (by decide) cell_5339_5508 cell_5508_5683

private theorem first_budget_5864_6243 : mass 5864 6243 ≤ 6604566371 :=
  append (by decide) (by decide) cell_5864_6050 cell_6050_6243

private theorem first_budget_5683_6243 : mass 5683 6243 ≤ 10758258816 :=
  append (by decide) (by decide) cell_5683_5864 first_budget_5864_6243

private theorem first_budget_5339_6243 : mass 5339 6243 ≤ 18201612887 :=
  append (by decide) (by decide) first_budget_5339_5683 first_budget_5683_6243

private theorem first_budget_4566_6243 : mass 4566 6243 ≤ 36028979620 :=
  append (by decide) (by decide) first_budget_4566_5339 first_budget_5339_6243

private theorem first_budget_6243_6646 : mass 6243 6646 ≤ 7006962897 :=
  append (by decide) (by decide) cell_6243_6441 cell_6441_6646

private theorem first_budget_6857_7300 : mass 6857 7300 ≤ 6939190143 :=
  append (by decide) (by decide) cell_6857_7075 cell_7075_7300

private theorem first_budget_6646_7300 : mass 6646 7300 ≤ 10645807214 :=
  append (by decide) (by decide) cell_6646_6857 first_budget_6857_7300

private theorem first_budget_6243_7300 : mass 6243 7300 ≤ 17652770111 :=
  append (by decide) (by decide) first_budget_6243_6646 first_budget_6646_7300

private theorem first_budget_7300_7771 : mass 7300 7771 ≤ 7288714298 :=
  append (by decide) (by decide) cell_7300_7532 cell_7532_7771

private theorem first_budget_7936_8248 : mass 7936 8248 ≤ 4072146927 :=
  append (by decide) (by decide) cell_7936_8018 cell_8018_8248

private theorem first_budget_7771_8248 : mass 7771 8248 ≤ 6233591116 :=
  append (by decide) (by decide) cell_7771_7936 first_budget_7936_8248

private theorem first_budget_7300_8248 : mass 7300 8248 ≤ 13522305414 :=
  append (by decide) (by decide) first_budget_7300_7771 first_budget_7771_8248

private theorem first_budget_6243_8248 : mass 6243 8248 ≤ 31175075525 :=
  append (by decide) (by decide) first_budget_6243_7300 first_budget_7300_8248

private theorem first_budget_4566_8248 : mass 4566 8248 ≤ 67204055145 :=
  append (by decide) (by decide) first_budget_4566_6243 first_budget_6243_8248

private theorem first_budget_2442_8248 : mass 2442 8248 ≤ 142711196845 :=
  append (by decide) (by decide) first_budget_2442_4566 first_budget_4566_8248

private theorem first_budget_699_8248 : mass 699 8248 ≤ 314832003994 :=
  append (by decide) (by decide) first_budget_699_2442 first_budget_2442_8248

theorem first_budget : mass 56 8248 ≤ 781221189444 :=
  append (by decide) (by decide) first_budget_56_699 first_budget_699_8248

private theorem second_budget_8018_8273 : mass 8018 8273 ≤ 3311424317 :=
  append (by decide) (by decide) cell_8018_8248 cell_8248_8273

private theorem second_budget_7936_8273 : mass 7936 8273 ≤ 4314101956 :=
  append (by decide) (by decide) cell_7936_8018 second_budget_8018_8273

private theorem second_budget_8273_8807 : mass 8273 8807 ≤ 6905353751 :=
  append (by decide) (by decide) cell_8273_8535 cell_8535_8807

private theorem second_budget_8807_9375 : mass 8807 9375 ≤ 6936217493 :=
  append (by decide) (by decide) cell_8807_9087 cell_9087_9375

private theorem second_budget_8273_9375 : mass 8273 9375 ≤ 13841571244 :=
  append (by decide) (by decide) second_budget_8273_8807 second_budget_8807_9375

private theorem second_budget_7936_9375 : mass 7936 9375 ≤ 18155673200 :=
  append (by decide) (by decide) second_budget_7936_8273 second_budget_8273_9375

private theorem second_budget_9673_10298 : mass 9673 10298 ≤ 6916310368 :=
  append (by decide) (by decide) cell_9673_9981 cell_9981_10298

private theorem second_budget_9375_10298 : mass 9375 10298 ≤ 10491680979 :=
  append (by decide) (by decide) cell_9375_9673 second_budget_9673_10298

private theorem second_budget_10298_10963 : mass 10298 10963 ≤ 6495205032 :=
  append (by decide) (by decide) cell_10298_10625 cell_10625_10963

private theorem second_budget_10963_11671 : mass 10963 11671 ≤ 6106330557 :=
  append (by decide) (by decide) cell_10963_11311 cell_11311_11671

private theorem second_budget_10298_11671 : mass 10298 11671 ≤ 12601535589 :=
  append (by decide) (by decide) second_budget_10298_10963 second_budget_10963_11671

private theorem second_budget_9375_11671 : mass 9375 11671 ≤ 23093216568 :=
  append (by decide) (by decide) second_budget_9375_10298 second_budget_10298_11671

private theorem second_budget_7936_11671 : mass 7936 11671 ≤ 41248889768 :=
  append (by decide) (by decide) second_budget_7936_9375 second_budget_9375_11671

private theorem second_budget_12041_12819 : mass 12041 12819 ≤ 6923880062 :=
  append (by decide) (by decide) cell_12041_12424 cell_12424_12819

private theorem second_budget_11671_12819 : mass 11671 12819 ≤ 10383550785 :=
  append (by decide) (by decide) cell_11671_12041 second_budget_12041_12819

private theorem second_budget_12819_13647 : mass 12819 13647 ≤ 6435007811 :=
  append (by decide) (by decide) cell_12819_13226 cell_13226_13647

private theorem second_budget_13647_14528 : mass 13647 14528 ≤ 6260726698 :=
  append (by decide) (by decide) cell_13647_14080 cell_14080_14528

private theorem second_budget_12819_14528 : mass 12819 14528 ≤ 12695734509 :=
  append (by decide) (by decide) second_budget_12819_13647 second_budget_13647_14528

private theorem second_budget_11671_14528 : mass 11671 14528 ≤ 23079285294 :=
  append (by decide) (by decide) second_budget_11671_12819 second_budget_12819_14528

private theorem second_budget_14528_15466 : mass 14528 15466 ≤ 7072962886 :=
  append (by decide) (by decide) cell_14528_14989 cell_14989_15466

private theorem second_budget_15466_16464 : mass 15466 16464 ≤ 6394789963 :=
  append (by decide) (by decide) cell_15466_15957 cell_15957_16464

private theorem second_budget_14528_16464 : mass 14528 16464 ≤ 13467752849 :=
  append (by decide) (by decide) second_budget_14528_15466 second_budget_15466_16464

private theorem second_budget_16464_17527 : mass 16464 17527 ≤ 6348539237 :=
  append (by decide) (by decide) cell_16464_16988 cell_16988_17527

private theorem second_budget_17527_18659 : mass 17527 18659 ≤ 6305370910 :=
  append (by decide) (by decide) cell_17527_18084 cell_18084_18659

private theorem second_budget_16464_18659 : mass 16464 18659 ≤ 12653910147 :=
  append (by decide) (by decide) second_budget_16464_17527 second_budget_17527_18659

private theorem second_budget_14528_18659 : mass 14528 18659 ≤ 26121662996 :=
  append (by decide) (by decide) second_budget_14528_16464 second_budget_16464_18659

private theorem second_budget_11671_18659 : mass 11671 18659 ≤ 49200948290 :=
  append (by decide) (by decide) second_budget_11671_14528 second_budget_14528_18659

private theorem second_budget_7936_18659 : mass 7936 18659 ≤ 90449838058 :=
  append (by decide) (by decide) second_budget_7936_11671 second_budget_11671_18659

private theorem second_budget_19252_20495 : mass 19252 20495 ≤ 6545097716 :=
  append (by decide) (by decide) cell_19252_19864 cell_19864_20495

private theorem second_budget_18659_20495 : mass 18659 20495 ≤ 9340558716 :=
  append (by decide) (by decide) cell_18659_19252 second_budget_19252_20495

private theorem second_budget_20495_21818 : mass 20495 21818 ≤ 6329746184 :=
  append (by decide) (by decide) cell_20495_21146 cell_21146_21818

private theorem second_budget_21818_23227 : mass 21818 23227 ≤ 6394424818 :=
  append (by decide) (by decide) cell_21818_22512 cell_22512_23227

private theorem second_budget_20495_23227 : mass 20495 23227 ≤ 12724171002 :=
  append (by decide) (by decide) second_budget_20495_21818 second_budget_21818_23227

private theorem second_budget_18659_23227 : mass 18659 23227 ≤ 22064729718 :=
  append (by decide) (by decide) second_budget_18659_20495 second_budget_20495_23227

private theorem second_budget_23227_24727 : mass 23227 24727 ≤ 6053893530 :=
  append (by decide) (by decide) cell_23227_23965 cell_23965_24727

private theorem second_budget_24727_26324 : mass 24727 26324 ≤ 6148178000 :=
  append (by decide) (by decide) cell_24727_25513 cell_25513_26324

private theorem second_budget_23227_26324 : mass 23227 26324 ≤ 12202071530 :=
  append (by decide) (by decide) second_budget_23227_24727 second_budget_24727_26324

private theorem second_budget_26324_28023 : mass 26324 28023 ≤ 6035968978 :=
  append (by decide) (by decide) cell_26324_27160 cell_27160_28023

private theorem second_budget_28023_29833 : mass 28023 29833 ≤ 5987204985 :=
  append (by decide) (by decide) cell_28023_28914 cell_28914_29833

private theorem second_budget_26324_29833 : mass 26324 29833 ≤ 12023173963 :=
  append (by decide) (by decide) second_budget_26324_28023 second_budget_28023_29833

private theorem second_budget_23227_29833 : mass 23227 29833 ≤ 24225245493 :=
  append (by decide) (by decide) second_budget_23227_26324 second_budget_26324_29833

private theorem second_budget_18659_29833 : mass 18659 29833 ≤ 46289975211 :=
  append (by decide) (by decide) second_budget_18659_23227 second_budget_23227_29833

private theorem second_budget_30781_32768 : mass 30781 32768 ≤ 6108641621 :=
  append (by decide) (by decide) cell_30781_31759 cell_31759_32768

private theorem second_budget_29833_32768 : mass 29833 32768 ≤ 9013322528 :=
  append (by decide) (by decide) cell_29833_30781 second_budget_30781_32768

private theorem second_budget_32768_34884 : mass 32768 34884 ≤ 6271463113 :=
  append (by decide) (by decide) cell_32768_33810 cell_33810_34884

private theorem second_budget_34884_37137 : mass 34884 37137 ≤ 5855631079 :=
  append (by decide) (by decide) cell_34884_35993 cell_35993_37137

private theorem second_budget_32768_37137 : mass 32768 37137 ≤ 12127094192 :=
  append (by decide) (by decide) second_budget_32768_34884 second_budget_34884_37137

private theorem second_budget_29833_37137 : mass 29833 37137 ≤ 21140416720 :=
  append (by decide) (by decide) second_budget_29833_32768 second_budget_32768_37137

private theorem second_budget_37137_39534 : mass 37137 39534 ≤ 5843544781 :=
  append (by decide) (by decide) cell_37137_38317 cell_38317_39534

private theorem second_budget_39534_42087 : mass 39534 42087 ≤ 5926372738 :=
  append (by decide) (by decide) cell_39534_40791 cell_40791_42087

private theorem second_budget_37137_42087 : mass 37137 42087 ≤ 11769917519 :=
  append (by decide) (by decide) second_budget_37137_39534 second_budget_39534_42087

private theorem second_budget_42087_44805 : mass 42087 44805 ≤ 5873665993 :=
  append (by decide) (by decide) cell_42087_43425 cell_43425_44805

private theorem second_budget_44805_47698 : mass 44805 47698 ≤ 5600123051 :=
  append (by decide) (by decide) cell_44805_46229 cell_46229_47698

private theorem second_budget_42087_47698 : mass 42087 47698 ≤ 11473789044 :=
  append (by decide) (by decide) second_budget_42087_44805 second_budget_44805_47698

private theorem second_budget_37137_47698 : mass 37137 47698 ≤ 23243706563 :=
  append (by decide) (by decide) second_budget_37137_42087 second_budget_42087_47698

private theorem second_budget_29833_47698 : mass 29833 47698 ≤ 44384123283 :=
  append (by decide) (by decide) second_budget_29833_37137 second_budget_37137_47698

private theorem second_budget_18659_47698 : mass 18659 47698 ≤ 90674098494 :=
  append (by decide) (by decide) second_budget_18659_29833 second_budget_29833_47698

private theorem second_budget_7936_47698 : mass 7936 47698 ≤ 181123936552 :=
  append (by decide) (by decide) second_budget_7936_18659 second_budget_18659_47698

private theorem second_budget_49213_52391 : mass 49213 52391 ≤ 5787833640 :=
  append (by decide) (by decide) cell_49213_50777 cell_50777_52391

private theorem second_budget_47698_52391 : mass 47698 52391 ≤ 8779534492 :=
  append (by decide) (by decide) cell_47698_49213 second_budget_49213_52391

private theorem second_budget_52391_55774 : mass 52391 55774 ≤ 5623022176 :=
  append (by decide) (by decide) cell_52391_54056 cell_54056_55774

private theorem second_budget_55774_59375 : mass 55774 59375 ≤ 5962624209 :=
  append (by decide) (by decide) cell_55774_57547 cell_57547_59375

private theorem second_budget_52391_59375 : mass 52391 59375 ≤ 11585646385 :=
  append (by decide) (by decide) second_budget_52391_55774 second_budget_55774_59375

private theorem second_budget_47698_59375 : mass 47698 59375 ≤ 20365180877 :=
  append (by decide) (by decide) second_budget_47698_52391 second_budget_52391_59375

private theorem second_budget_59375_63209 : mass 59375 63209 ≤ 5453417417 :=
  append (by decide) (by decide) cell_59375_61262 cell_61262_63209

private theorem second_budget_63209_67291 : mass 63209 67291 ≤ 5672788068 :=
  append (by decide) (by decide) cell_63209_65218 cell_65218_67291

private theorem second_budget_59375_67291 : mass 59375 67291 ≤ 11126205485 :=
  append (by decide) (by decide) second_budget_59375_63209 second_budget_63209_67291

private theorem second_budget_67291_71635 : mass 67291 71635 ≤ 5570406828 :=
  append (by decide) (by decide) cell_67291_69429 cell_69429_71635

private theorem second_budget_71635_76261 : mass 71635 76261 ≤ 5600728217 :=
  append (by decide) (by decide) cell_71635_73912 cell_73912_76261

private theorem second_budget_67291_76261 : mass 67291 76261 ≤ 11171135045 :=
  append (by decide) (by decide) second_budget_67291_71635 second_budget_71635_76261

private theorem second_budget_59375_76261 : mass 59375 76261 ≤ 22297340530 :=
  append (by decide) (by decide) second_budget_59375_67291 second_budget_67291_76261

private theorem second_budget_47698_76261 : mass 47698 76261 ≤ 42662521407 :=
  append (by decide) (by decide) second_budget_47698_59375 second_budget_59375_76261

private theorem second_budget_78684_83765 : mass 78684 83765 ≤ 5592358761 :=
  append (by decide) (by decide) cell_78684_81185 cell_81185_83765

private theorem second_budget_76261_83765 : mass 76261 83765 ≤ 8329100507 :=
  append (by decide) (by decide) cell_76261_78684 second_budget_78684_83765

private theorem second_budget_83765_89174 : mass 83765 89174 ≤ 5379650722 :=
  append (by decide) (by decide) cell_83765_86427 cell_86427_89174

private theorem second_budget_89174_94932 : mass 89174 94932 ≤ 5586883586 :=
  append (by decide) (by decide) cell_89174_92008 cell_92008_94932

private theorem second_budget_83765_94932 : mass 83765 94932 ≤ 10966534308 :=
  append (by decide) (by decide) second_budget_83765_89174 second_budget_89174_94932

private theorem second_budget_76261_94932 : mass 76261 94932 ≤ 19295634815 :=
  append (by decide) (by decide) second_budget_76261_83765 second_budget_83765_94932

private theorem second_budget_94932_101061 : mass 94932 101061 ≤ 5372147116 :=
  append (by decide) (by decide) cell_94932_97949 cell_97949_101061

private theorem second_budget_101061_107587 : mass 101061 107587 ≤ 5383200796 :=
  append (by decide) (by decide) cell_101061_104273 cell_104273_107587

private theorem second_budget_94932_107587 : mass 94932 107587 ≤ 10755347912 :=
  append (by decide) (by decide) second_budget_94932_101061 second_budget_101061_107587

private theorem second_budget_107587_114534 : mass 107587 114534 ≤ 5334978266 :=
  append (by decide) (by decide) cell_107587_111006 cell_111006_114534

private theorem second_budget_114534_121929 : mass 114534 121929 ≤ 5390306912 :=
  append (by decide) (by decide) cell_114534_118174 cell_118174_121929

private theorem second_budget_107587_121929 : mass 107587 121929 ≤ 10725285178 :=
  append (by decide) (by decide) second_budget_107587_114534 second_budget_114534_121929

private theorem second_budget_94932_121929 : mass 94932 121929 ≤ 21480633090 :=
  append (by decide) (by decide) second_budget_94932_107587 second_budget_107587_121929

private theorem second_budget_76261_121929 : mass 76261 121929 ≤ 40776267905 :=
  append (by decide) (by decide) second_budget_76261_94932 second_budget_94932_121929

private theorem second_budget_47698_121929 : mass 47698 121929 ≤ 83438789312 :=
  append (by decide) (by decide) second_budget_47698_76261 second_budget_76261_121929

private theorem second_budget_125804_133927 : mass 125804 133927 ≤ 5268669769 :=
  append (by decide) (by decide) cell_125804_129802 cell_129802_133927

private theorem second_budget_121929_133927 : mass 121929 133927 ≤ 7998002517 :=
  append (by decide) (by decide) cell_121929_125804 second_budget_125804_133927

private theorem second_budget_133927_142575 : mass 133927 142575 ≤ 5369044708 :=
  append (by decide) (by decide) cell_133927_138183 cell_138183_142575

private theorem second_budget_142575_151781 : mass 142575 151781 ≤ 5256560969 :=
  append (by decide) (by decide) cell_142575_147106 cell_147106_151781

private theorem second_budget_133927_151781 : mass 133927 151781 ≤ 10625605677 :=
  append (by decide) (by decide) second_budget_133927_142575 second_budget_142575_151781

private theorem second_budget_121929_151781 : mass 121929 151781 ≤ 18623608194 :=
  append (by decide) (by decide) second_budget_121929_133927 second_budget_133927_151781

private theorem second_budget_151781_161581 : mass 151781 161581 ≤ 5177938434 :=
  append (by decide) (by decide) cell_151781_156604 cell_156604_161581

private theorem second_budget_161581_172015 : mass 161581 172015 ≤ 5102832410 :=
  append (by decide) (by decide) cell_161581_166716 cell_166716_172015

private theorem second_budget_151781_172015 : mass 151781 172015 ≤ 10280770844 :=
  append (by decide) (by decide) second_budget_151781_161581 second_budget_161581_172015

private theorem second_budget_172015_183121 : mass 172015 183121 ≤ 5210742836 :=
  append (by decide) (by decide) cell_172015_177481 cell_177481_183121

private theorem second_budget_183121_194946 : mass 183121 194946 ≤ 5171084085 :=
  append (by decide) (by decide) cell_183121_188941 cell_188941_194946

private theorem second_budget_172015_194946 : mass 172015 194946 ≤ 10381826921 :=
  append (by decide) (by decide) second_budget_172015_183121 second_budget_183121_194946

private theorem second_budget_151781_194946 : mass 151781 194946 ≤ 20662597765 :=
  append (by decide) (by decide) second_budget_151781_172015 second_budget_172015_194946

private theorem second_budget_121929_194946 : mass 121929 194946 ≤ 39286205959 :=
  append (by decide) (by decide) second_budget_121929_151781 second_budget_151781_194946

private theorem second_budget_201141_214129 : mass 201141 214129 ≤ 5140712634 :=
  append (by decide) (by decide) cell_201141_207533 cell_207533_214129

private theorem second_budget_194946_214129 : mass 194946 214129 ≤ 7681205776 :=
  append (by decide) (by decide) cell_194946_201141 second_budget_201141_214129

private theorem second_budget_214129_227955 : mass 214129 227955 ≤ 5059257071 :=
  append (by decide) (by decide) cell_214129_220934 cell_220934_227955

private theorem second_budget_227955_242674 : mass 227955 242674 ≤ 5046662532 :=
  append (by decide) (by decide) cell_227955_235199 cell_235199_242674

private theorem second_budget_214129_242674 : mass 214129 242674 ≤ 10105919603 :=
  append (by decide) (by decide) second_budget_214129_227955 second_budget_227955_242674

private theorem second_budget_194946_242674 : mass 194946 242674 ≤ 17787125379 :=
  append (by decide) (by decide) second_budget_194946_214129 second_budget_214129_242674

private theorem second_budget_242674_258343 : mass 242674 258343 ≤ 5032239028 :=
  append (by decide) (by decide) cell_242674_250386 cell_250386_258343

private theorem second_budget_258343_275024 : mass 258343 275024 ≤ 5007619564 :=
  append (by decide) (by decide) cell_258343_266553 cell_266553_275024

private theorem second_budget_242674_275024 : mass 242674 275024 ≤ 10039858592 :=
  append (by decide) (by decide) second_budget_242674_258343 second_budget_258343_275024

private theorem second_budget_275024_292783 : mass 275024 292783 ≤ 4961837202 :=
  append (by decide) (by decide) cell_275024_283765 cell_283765_292783

private theorem second_budget_292783_306944 : mass 292783 306944 ≤ 3733875964 :=
  append (by decide) (by decide) cell_292783_302087 cell_302087_306944

private theorem second_budget_275024_306944 : mass 275024 306944 ≤ 8695713166 :=
  append (by decide) (by decide) second_budget_275024_292783 second_budget_292783_306944

private theorem second_budget_242674_306944 : mass 242674 306944 ≤ 18735571758 :=
  append (by decide) (by decide) second_budget_242674_275024 second_budget_275024_306944

private theorem second_budget_194946_306944 : mass 194946 306944 ≤ 36522697137 :=
  append (by decide) (by decide) second_budget_194946_242674 second_budget_242674_306944

private theorem second_budget_121929_306944 : mass 121929 306944 ≤ 75808903096 :=
  append (by decide) (by decide) second_budget_121929_194946 second_budget_194946_306944

private theorem second_budget_47698_306944 : mass 47698 306944 ≤ 159247692408 :=
  append (by decide) (by decide) second_budget_47698_121929 second_budget_121929_306944

theorem second_budget : mass 7936 306944 ≤ 340371628960 :=
  append (by decide) (by decide) second_budget_7936_47698 second_budget_47698_306944

end ChenSections.WindowSieve
