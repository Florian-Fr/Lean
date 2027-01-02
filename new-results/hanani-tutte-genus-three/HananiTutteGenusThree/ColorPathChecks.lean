import HananiTutteGenusThree.PlanarizationCertificate

namespace HananiTutteGenusThree.Planarization

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

/-! Each original edge is subdivided into a literal list of tagged vertices of the ribbon
triangulation. Codes below 306 are original vertex centers; edge centers start at 306;
left ports start at 1226. -/
def expandedColor0 : List Nat := [0,1226,306,1227,7,1228,307,1229,8,1230,308,1231,9,1232,309,1233,6,1234,310,1235,5,1236,311,1237,13,1238,312,1239,14,1240,313,1241,12,1242,314,1243,19,1244,315,1245,11,1246,316,1247,10,1248,317,1249,32,1250,318,1251,30,1252,319,1253,35,1254,320,1255,24,1256,321,1257,26,1258,322,1259,33,1260,323,1261,21,1262,324,1263,16,1264,325,1265,37,1266,326,1267,51,1268,327,1269,39,1270,328,1271,47,1272,329,1273,49,1274,330,1275,48,1276,331,1277,42,1278,332,1279,44,1280,333,1281,46,1282,334,1283,45,1284,335,1285,40,1286,336,1287,34,1288,337,1289,31,1290,338,1291,23,1292,339,1293,36,1294,340,1295,28,1296,341,1297,27,1298,342,1299,29,1300,343,1301,25,1302,344,1303,22,1304,345,1305,20,1306,346,1307,17,1308,347,1309,15,1310,348,1311,18,1312,349,1313,43,1314,350,1315,50,1316,351,1317,38,1318,352,1319,41,1320,353,1321,3]
def expandedColor1 : List Nat := [0,1322,354,1323,7,1324,355,1325,75,1326,356,1327,77,1328,357,1329,84,1330,358,1331,86,1332,359,1333,89,1334,360,1335,104,1336,361,1337,113,1338,362,1339,110,1340,363,1341,100,1342,364,1343,112,1344,365,1345,107,1346,366,1347,103,1348,367,1349,96,1350,368,1351,109,1352,369,1353,99,1354,370,1355,85,1356,371,1357,87,1358,372,1359,90,1360,373,1361,91,1362,374,1363,88,1364,375,1365,111,1366,376,1367,98,1368,377,1369,93,1370,378,1371,92,1372,379,1373,106,1374,380,1375,108,1376,381,1377,102,1378,382,1379,101,1380,383,1381,97,1382,384,1383,94,1384,385,1385,59,1386,386,1387,37,1388,387,1389,61,1390,388,1391,58,1392,389,1393,60,1394,390,1395,20,1396,391,1397,53,1398,392,1399,54,1400,393,1401,62,1402,394,1403,55,1404,395,1405,57,1406,396,1407,56,1408,397,1409,5,1410,398,1411,6,1412,399,1413,67,1414,400,1415,79,1416,401,1417,83,1418,402,1419,81,1420,403,1421,80,1422,404,1423,78,1424,405,1425,64,1426,406,1427,82,1428,407,1429,76,1430,408,1431,8,1432,409,1433,52,1434,410,1435,68,1436,411,1437,74,1438,412,1439,69,1440,413,1441,66,1442,414,1443,71,1444,415,1445,70,1446,416,1447,73,1448,417,1449,65,1450,418,1451,72,1452,419,1453,63,1454,420,1455,21,1456,421,1457,95,1458,422,1459,38,1460,423,1461,105,1462,424,1463,3]
def expandedColor2 : List Nat := [0,1464,425,1465,114,1466,426,1467,75,1468,427,1469,76,1470,428,1471,9,1472,429,1473,52,1474,430,1475,126,1476,431,1477,117,1478,432,1479,123,1480,433,1481,118,1482,434,1483,92,1484,435,1485,124,1486,436,1487,122,1488,437,1489,120,1490,438,1491,127,1492,439,1493,121,1494,440,1495,115,1496,441,1497,125,1498,442,1499,119,1500,443,1501,116,1502,444,1503,4]
def expandedColor3 : List Nat := [0,1504,445,1505,114,1506,446,1507,77,1508,447,1509,84,1510,448,1511,138,1512,449,1513,129,1514,450,1515,135,1516,451,1517,130,1518,452,1519,93,1520,453,1521,136,1522,454,1523,134,1524,455,1525,132,1526,456,1527,139,1528,457,1529,133,1530,458,1531,149,1532,459,1533,144,1534,460,1535,142,1536,461,1537,146,1538,462,1539,148,1540,463,1541,143,1542,464,1543,150,1544,465,1545,85,1546,466,1547,151,1548,467,1549,147,1550,468,1551,145,1552,469,1553,141,1554,470,1555,128,1556,471,1557,131,1558,472,1559,137,1560,473,1561,115,1562,474,1563,140,1564,475,1565,4]
def expandedColor4 : List Nat := [1,1566,476,1567,78,1568,477,1569,64,1570,478,1571,79,1572,479,1573,180,1574,480,1575,177,1576,481,1577,176,1578,482,1579,189,1580,483,1581,184,1582,484,1583,186,1584,485,1585,188,1586,486,1587,190,1588,487,1589,191,1590,488,1591,187,1592,489,1593,196,1594,490,1595,54,1596,491,1597,11,1598,492,1599,10,1600,493,1601,53,1602,494,1603,175,1604,495,1605,157,1606,496,1607,154,1608,497,1609,152,1610,498,1611,153,1612,499,1613,158,1614,500,1615,155,1616,501,1617,156,1618,502,1619,179,1620,503,1621,181,1622,504,1623,178,1624,505,1625,170,1626,506,1627,173,1628,507,1629,40,1630,508,1631,182,1632,509,1633,183,1634,510,1635,23,1636,511,1637,167,1638,512,1639,166,1640,513,1641,164,1642,514,1643,168,1644,515,1645,163,1646,516,1647,22,1648,517,1649,161,1650,518,1651,159,1652,519,1653,39,1654,520,1655,160,1656,521,1657,162,1658,522,1659,94,1660,523,1661,63,1662,524,1663,172,1664,525,1665,165,1666,526,1667,174,1668,527,1669,169,1670,528,1671,171,1672,529,1673,193,1674,530,1675,192,1676,531,1677,195,1678,532,1679,24,1680,533,1681,185,1682,534,1683,194,1684,535,1685,95,1686,536,1687,41,1688,537,1689,3]
def expandedColor5 : List Nat := [1,1690,538,1691,80,1692,539,1693,176,1694,540,1695,200,1696,541,1697,184,1698,542,1699,199,1700,543,1701,197,1702,544,1703,202,1704,545,1705,152,1706,546,1707,198,1708,547,1709,164,1710,548,1711,201,1712,549,1713,207,1714,550,1715,25,1716,551,1717,204,1718,552,1719,42,1720,553,1721,205,1722,554,1723,203,1724,555,1725,206,1726,556,1727,208,1728,557,1729,210,1730,558,1731,213,1732,559,1733,211,1734,560,1735,140,1736,561,1737,212,1738,562,1739,209,1740,563,1741,116,1742,564,1743,128,1744,565,1745,141,1746,566,1747,96,1748,567,1749,214,1750,568,1751,216,1752,569,1753,215,1754,570,1755,217,1756,571,1757,86,1758,572,1759,226,1760,573,1761,129,1762,574,1763,117,1764,575,1765,219,1766,576,1767,223,1768,577,1769,225,1770,578,1771,221,1772,579,1773,220,1774,580,1775,218,1776,581,1777,65,1778,582,1779,165,1780,583,1781,26,1782,584,1783,185,1784,585,1785,43,1786,586,1787,222,1788,587,1789,224,1790,588,1791,3]
def expandedColor6 : List Nat := [1,1792,589,1793,81,1794,590,1795,177,1796,591,1797,200,1798,592,1799,189,1800,593,1801,156,1802,594,1803,179,1804,595,1805,82,1806,596,1807,67,1808,597,1809,242,1810,598,1811,186,1812,599,1813,199,1814,600,1815,155,1816,601,1817,243,1818,602,1819,178,1820,603,1821,239,1822,604,1823,236,1824,605,1825,45,1826,606,1827,244,1828,607,1829,28,1830,608,1831,245,1832,609,1833,167,1834,610,1835,166,1836,611,1837,233,1838,612,1839,27,1840,613,1841,227,1842,614,1843,230,1844,615,1845,44,1846,616,1847,231,1848,617,1849,229,1850,618,1851,232,1852,619,1853,208,1854,620,1855,97,1856,621,1857,238,1858,622,1859,218,1860,623,1861,240,1862,624,1863,235,1864,625,1865,237,1866,626,1867,66,1868,627,1869,241,1870,628,1871,12,1872,629,1873,55,1874,630,1875,187,1876,631,1877,234,1878,632,1879,154,1880,633,1881,198,1882,634,1883,153,1884,635,1885,228,1886,636,1887,197,1888,637,1889,188,1890,638,1891,246,1892,639,1893,56,1894,640,1895,13,1896,641,1897,68,1898,642,1899,253,1900,643,1901,219,1902,644,1903,250,1904,645,1905,118,1906,646,1907,130,1908,647,1909,98,1910,648,1911,251,1912,649,1913,249,1914,650,1915,248,1916,651,1917,254,1918,652,1919,252,1920,653,1921,142,1922,654,1923,247,1924,655,1925,258,1926,656,1927,259,1928,657,1929,260,1930,658,1931,143,1932,659,1933,261,1934,660,1935,87,1936,661,1937,100,1938,662,1939,262,1940,663,1941,99,1942,664,1943,257,1944,665,1945,256,1946,666,1947,255,1948,667,1949,131,1950,668,1951,119,1952,669,1953,209,1954,670,1955,4]
def expandedColor7 : List Nat := [1,1956,671,1957,83,1958,672,1959,180,1960,673,1961,242,1962,674,1963,246,1964,675,1965,190,1966,676,1967,191,1968,677,1969,57,1970,678,1971,14,1972,679,1973,272,1974,680,1975,69,1976,681,1977,268,1978,682,1979,271,1980,683,1981,276,1982,684,1983,235,1984,685,1985,70,1986,686,1987,169,1988,687,1989,192,1990,688,1991,30,1992,689,1993,15,1994,690,1995,58,1996,691,1997,159,1998,692,1999,47,2000,693,2001,273,2002,694,2003,203,2004,695,2005,229,2006,696,2007,264,2008,697,2009,46,2010,698,2011,263,2012,699,2013,227,2014,700,2015,29,2016,701,2017,266,2018,702,2019,201,2020,703,2021,168,2022,704,2023,157,2024,705,2025,234,2026,706,2027,202,2028,707,2029,228,2030,708,2031,158,2032,709,2033,243,2034,710,2035,181,2036,711,2037,270,2038,712,2039,267,2040,713,2041,274,2042,714,2043,265,2044,715,2045,210,2046,716,2047,101,2048,717,2049,269,2050,718,2051,220,2052,719,2053,221,2054,720,2055,275,2056,721,2057,102,2058,722,2059,120,2060,723,2061,132,2062,724,2063,248,2064,725,2065,282,2066,726,2067,284,2068,727,2069,285,2070,728,2071,88,2072,729,2073,104,2074,730,2075,283,2076,731,2077,280,2078,732,2079,281,2080,733,2081,279,2082,734,2083,214,2084,735,2085,103,2086,736,2087,145,2088,737,2089,255,2090,738,2091,258,2092,739,2093,247,2094,740,2095,144,2096,741,2097,277,2098,742,2099,278,2100,743,2101,286,2102,744,2103,133,2104,745,2105,121,2106,746,2107,211,2108,747,2109,4]
def expandedColor8 : List Nat := [2,2110,748,2111,182,2112,749,2113,244,2114,750,2115,263,2116,751,2117,230,2118,752,2119,204,2120,753,2121,48,2122,754,2123,287,2124,755,2125,273,2126,756,2127,160,2128,757,2129,289,2130,758,2131,59,2132,759,2133,16,2134,760,2135,222,2136,761,2137,288,2138,762,2139,105,2140,763,2141,3]
def expandedColor9 : List Nat := [2,2142,764,2143,291,2144,765,2145,31,2146,766,2147,170,2148,767,2149,290,2150,768,2151,236,2152,769,2153,267,2154,770,2155,274,2156,771,2157,264,2158,772,2159,231,2160,773,2161,205,2162,774,2163,287,2164,775,2165,49,2166,776,2167,161,2168,777,2169,60,2170,778,2171,17,2172,779,2173,32,2174,780,2175,193,2176,781,2177,171,2178,782,2179,71,2180,783,2181,237,2182,784,2183,268,2184,785,2185,223,2186,786,2187,250,2188,787,2189,123,2190,788,2191,135,2192,789,2193,299,2194,790,2195,89,2196,791,2197,283,2198,792,2199,296,2200,793,2201,297,2202,794,2203,215,2204,795,2205,295,2206,796,2207,107,2208,797,2209,147,2210,798,2211,256,2212,799,2213,259,2214,800,2215,146,2216,801,2217,293,2218,802,2219,294,2220,803,2221,282,2222,804,2223,249,2224,805,2225,134,2226,806,2227,122,2228,807,2229,292,2230,808,2231,106,2232,809,2233,298,2234,810,2235,275,2236,811,2237,269,2238,812,2239,238,2240,813,2241,72,2242,814,2243,172,2244,815,2245,33,2246,816,2247,194,2248,817,2249,50,2250,818,2251,288,2252,819,2253,224,2254,820,2255,3]
def expandedColor10 : List Nat := [2,2256,821,2257,300,2258,822,2259,34,2260,823,2261,173,2262,824,2263,290,2264,825,2265,239,2266,826,2267,270,2268,827,2269,265,2270,828,2271,232,2272,829,2273,206,2274,830,2275,162,2276,831,2277,289,2278,832,2279,51,2280,833,2281,61,2282,834,2283,18,2284,835,2285,35,2286,836,2287,195,2288,837,2289,174,2290,838,2291,73,2292,839,2293,240,2294,840,2295,276,2296,841,2297,271,2298,842,2299,225,2300,843,2301,298,2302,844,2303,108,2304,845,2305,292,2306,846,2307,124,2308,847,2309,136,2310,848,2311,251,2312,849,2313,284,2314,850,2315,301,2316,851,2317,304,2318,852,2319,90,2320,853,2321,110,2322,854,2323,305,2324,855,2325,296,2326,856,2327,280,2328,857,2329,303,2330,858,2331,295,2332,859,2333,216,2334,860,2335,279,2336,861,2337,109,2338,862,2339,302,2340,863,2341,260,2342,864,2343,148,2344,865,2345,293,2346,866,2347,252,2348,867,2349,277,2350,868,2351,149,2352,869,2353,137,2354,870,2355,125,2356,871,2357,212,2358,872,2359,4]
def expandedColor11 : List Nat := [2,2360,873,2361,300,2362,874,2363,291,2364,875,2365,183,2366,876,2367,36,2368,877,2369,245,2370,878,2371,233,2372,879,2373,266,2374,880,2375,207,2376,881,2377,163,2378,882,2379,175,2380,883,2381,196,2382,884,2383,62,2384,885,2385,19,2386,886,2387,241,2388,887,2389,272,2390,888,2391,74,2392,889,2393,253,2394,890,2395,126,2396,891,2397,138,2398,892,2399,226,2400,893,2401,299,2402,894,2403,111,2404,895,2405,285,2406,896,2407,91,2408,897,2409,113,2410,898,2411,305,2412,899,2413,262,2414,900,2415,281,2416,901,2417,297,2418,902,2419,217,2420,903,2421,303,2422,904,2423,112,2424,905,2425,151,2426,906,2427,257,2428,907,2429,302,2430,908,2431,150,2432,909,2433,261,2434,910,2435,304,2436,911,2437,301,2438,912,2439,294,2440,913,2441,254,2442,914,2443,278,2444,915,2445,286,2446,916,2447,139,2448,917,2449,127,2450,918,2451,213,2452,919,2453,4]

def expandedNodes : Chunked (List Nat) := ⟨12, [[expandedColor0,expandedColor1,expandedColor2,expandedColor3,expandedColor4,expandedColor5,expandedColor6,expandedColor7,expandedColor8,expandedColor9,expandedColor10,expandedColor11]]⟩

def node (c j : Nat) : Nat := lg (row expandedNodes c) j

def ValidNode (x : Nat) : Prop := x<306 ∨ (306≤x ∧ x<920) ∨ (1226≤x ∧ x<2454)
instance (x : Nat) : Decidable (ValidNode x) := by unfold ValidNode; infer_instance

def nonVertexOwner (x : Nat) : Nat :=
  ng colors (if x<920 then x-306 else (x-1226)/2)

def NodeProps (c j : Nat) : Prop :=
  ValidNode (node c j) ∧ (row expandedNodes c).idxOf (node c j)=j ∧
    (306≤node c j → nonVertexOwner (node c j)=c)
instance (c j : Nat) : Decidable (NodeProps c j) := by unfold NodeProps; infer_instance

def dartNode (d k : Nat) : Nat :=
  match k with
  | 0 => tail d
  | 1 => 1226+d
  | 2 => 306+d/2
  | 3 => 1226+rev d
  | _ => head d

def StepProps (c j : Nat) : Prop :=
  let d := lg (row paths c) (j/4)
  d<1228 ∧ color d=c ∧
    node c j=dartNode d (j%4) ∧ node c (j+1)=dartNode d (j%4+1) ∧
    (node c j≥306 ∨ node c (j+1)≥306)
instance (c j : Nat) : Decidable (StepProps c j) := by unfold StepProps; infer_instance

def VertexMemberProps (c v : Nat) : Prop :=
  (row expandedNodes c).contains v = (row rotations v).any (fun d => color d==c)
instance (c v : Nat) : Decidable (VertexMemberProps c v) := by unfold VertexMemberProps; infer_instance

theorem nodes0Chunk0 : checkRange 0 24 (fun j => decide (NodeProps 0 j)) = true := by decide
theorem nodes0Chunk1 : checkRange 24 24 (fun j => decide (NodeProps 0 j)) = true := by decide
theorem nodes0Chunk2 : checkRange 48 24 (fun j => decide (NodeProps 0 j)) = true := by decide
theorem nodes0Chunk3 : checkRange 72 24 (fun j => decide (NodeProps 0 j)) = true := by decide
theorem nodes0Chunk4 : checkRange 96 24 (fun j => decide (NodeProps 0 j)) = true := by decide
theorem nodes0Chunk5 : checkRange 120 24 (fun j => decide (NodeProps 0 j)) = true := by decide
theorem nodes0Chunk6 : checkRange 144 24 (fun j => decide (NodeProps 0 j)) = true := by decide
theorem nodes0Chunk7 : checkRange 168 24 (fun j => decide (NodeProps 0 j)) = true := by decide
theorem nodes0Chunk8 : checkRange 192 1 (fun j => decide (NodeProps 0 j)) = true := by decide

theorem nodes0_valid (i : Nat) (hi : i < 193) : ((fun j => decide (NodeProps 0 j))) i = true := by
  by_cases h0 : i < 96
  ·
      by_cases h1 : i < 48
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound nodes0Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound nodes0Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i < 72
          ·
              exact checkRange_sound nodes0Chunk2 (by omega) (by omega)
          ·
              exact checkRange_sound nodes0Chunk3 (by omega) (by omega)
  ·
      by_cases h4 : i < 144
      ·
          by_cases h5 : i < 120
          ·
              exact checkRange_sound nodes0Chunk4 (by omega) (by omega)
          ·
              exact checkRange_sound nodes0Chunk5 (by omega) (by omega)
      ·
          by_cases h6 : i < 168
          ·
              exact checkRange_sound nodes0Chunk6 (by omega) (by omega)
          ·
              by_cases h7 : i < 192
              ·
                  exact checkRange_sound nodes0Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes0Chunk8 (by omega) (by omega)

theorem steps0Chunk0 : checkRange 0 32 (fun j => decide (StepProps 0 j)) = true := by decide
theorem steps0Chunk1 : checkRange 32 32 (fun j => decide (StepProps 0 j)) = true := by decide
theorem steps0Chunk2 : checkRange 64 32 (fun j => decide (StepProps 0 j)) = true := by decide
theorem steps0Chunk3 : checkRange 96 32 (fun j => decide (StepProps 0 j)) = true := by decide
theorem steps0Chunk4 : checkRange 128 32 (fun j => decide (StepProps 0 j)) = true := by decide
theorem steps0Chunk5 : checkRange 160 32 (fun j => decide (StepProps 0 j)) = true := by decide

theorem steps0_valid (i : Nat) (hi : i < 192) : ((fun j => decide (StepProps 0 j))) i = true := by
  by_cases h0 : i < 96
  ·
      by_cases h1 : i < 32
      ·
          exact checkRange_sound steps0Chunk0 (by omega) (by omega)
      ·
          by_cases h2 : i < 64
          ·
              exact checkRange_sound steps0Chunk1 (by omega) (by omega)
          ·
              exact checkRange_sound steps0Chunk2 (by omega) (by omega)
  ·
      by_cases h3 : i < 128
      ·
          exact checkRange_sound steps0Chunk3 (by omega) (by omega)
      ·
          by_cases h4 : i < 160
          ·
              exact checkRange_sound steps0Chunk4 (by omega) (by omega)
          ·
              exact checkRange_sound steps0Chunk5 (by omega) (by omega)

theorem member0Chunk0 : checkRange 0 24 (fun v => decide (VertexMemberProps 0 v)) = true := by decide
theorem member0Chunk1 : checkRange 24 24 (fun v => decide (VertexMemberProps 0 v)) = true := by decide
theorem member0Chunk2 : checkRange 48 24 (fun v => decide (VertexMemberProps 0 v)) = true := by decide
theorem member0Chunk3 : checkRange 72 24 (fun v => decide (VertexMemberProps 0 v)) = true := by decide
theorem member0Chunk4 : checkRange 96 24 (fun v => decide (VertexMemberProps 0 v)) = true := by decide
theorem member0Chunk5 : checkRange 120 24 (fun v => decide (VertexMemberProps 0 v)) = true := by decide
theorem member0Chunk6 : checkRange 144 24 (fun v => decide (VertexMemberProps 0 v)) = true := by decide
theorem member0Chunk7 : checkRange 168 24 (fun v => decide (VertexMemberProps 0 v)) = true := by decide
theorem member0Chunk8 : checkRange 192 24 (fun v => decide (VertexMemberProps 0 v)) = true := by decide
theorem member0Chunk9 : checkRange 216 24 (fun v => decide (VertexMemberProps 0 v)) = true := by decide
theorem member0Chunk10 : checkRange 240 24 (fun v => decide (VertexMemberProps 0 v)) = true := by decide
theorem member0Chunk11 : checkRange 264 24 (fun v => decide (VertexMemberProps 0 v)) = true := by decide
theorem member0Chunk12 : checkRange 288 18 (fun v => decide (VertexMemberProps 0 v)) = true := by decide

theorem member0_valid (i : Nat) (hi : i < 306) : ((fun v => decide (VertexMemberProps 0 v))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound member0Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound member0Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound member0Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound member0Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound member0Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound member0Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound member0Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound member0Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound member0Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound member0Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound member0Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound member0Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound member0Chunk12 (by omega) (by omega)

theorem nodes1Chunk0 : checkRange 0 24 (fun j => decide (NodeProps 1 j)) = true := by decide
theorem nodes1Chunk1 : checkRange 24 24 (fun j => decide (NodeProps 1 j)) = true := by decide
theorem nodes1Chunk2 : checkRange 48 24 (fun j => decide (NodeProps 1 j)) = true := by decide
theorem nodes1Chunk3 : checkRange 72 24 (fun j => decide (NodeProps 1 j)) = true := by decide
theorem nodes1Chunk4 : checkRange 96 24 (fun j => decide (NodeProps 1 j)) = true := by decide
theorem nodes1Chunk5 : checkRange 120 24 (fun j => decide (NodeProps 1 j)) = true := by decide
theorem nodes1Chunk6 : checkRange 144 24 (fun j => decide (NodeProps 1 j)) = true := by decide
theorem nodes1Chunk7 : checkRange 168 24 (fun j => decide (NodeProps 1 j)) = true := by decide
theorem nodes1Chunk8 : checkRange 192 24 (fun j => decide (NodeProps 1 j)) = true := by decide
theorem nodes1Chunk9 : checkRange 216 24 (fun j => decide (NodeProps 1 j)) = true := by decide
theorem nodes1Chunk10 : checkRange 240 24 (fun j => decide (NodeProps 1 j)) = true := by decide
theorem nodes1Chunk11 : checkRange 264 21 (fun j => decide (NodeProps 1 j)) = true := by decide

theorem nodes1_valid (i : Nat) (hi : i < 285) : ((fun j => decide (NodeProps 1 j))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound nodes1Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound nodes1Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes1Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound nodes1Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound nodes1Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes1Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound nodes1Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound nodes1Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes1Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 240
          ·
              exact checkRange_sound nodes1Chunk9 (by omega) (by omega)
          ·
              by_cases h10 : i < 264
              ·
                  exact checkRange_sound nodes1Chunk10 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes1Chunk11 (by omega) (by omega)

theorem steps1Chunk0 : checkRange 0 32 (fun j => decide (StepProps 1 j)) = true := by decide
theorem steps1Chunk1 : checkRange 32 32 (fun j => decide (StepProps 1 j)) = true := by decide
theorem steps1Chunk2 : checkRange 64 32 (fun j => decide (StepProps 1 j)) = true := by decide
theorem steps1Chunk3 : checkRange 96 32 (fun j => decide (StepProps 1 j)) = true := by decide
theorem steps1Chunk4 : checkRange 128 32 (fun j => decide (StepProps 1 j)) = true := by decide
theorem steps1Chunk5 : checkRange 160 32 (fun j => decide (StepProps 1 j)) = true := by decide
theorem steps1Chunk6 : checkRange 192 32 (fun j => decide (StepProps 1 j)) = true := by decide
theorem steps1Chunk7 : checkRange 224 32 (fun j => decide (StepProps 1 j)) = true := by decide
theorem steps1Chunk8 : checkRange 256 28 (fun j => decide (StepProps 1 j)) = true := by decide

theorem steps1_valid (i : Nat) (hi : i < 284) : ((fun j => decide (StepProps 1 j))) i = true := by
  by_cases h0 : i < 128
  ·
      by_cases h1 : i < 64
      ·
          by_cases h2 : i < 32
          ·
              exact checkRange_sound steps1Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound steps1Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i < 96
          ·
              exact checkRange_sound steps1Chunk2 (by omega) (by omega)
          ·
              exact checkRange_sound steps1Chunk3 (by omega) (by omega)
  ·
      by_cases h4 : i < 192
      ·
          by_cases h5 : i < 160
          ·
              exact checkRange_sound steps1Chunk4 (by omega) (by omega)
          ·
              exact checkRange_sound steps1Chunk5 (by omega) (by omega)
      ·
          by_cases h6 : i < 224
          ·
              exact checkRange_sound steps1Chunk6 (by omega) (by omega)
          ·
              by_cases h7 : i < 256
              ·
                  exact checkRange_sound steps1Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound steps1Chunk8 (by omega) (by omega)

theorem member1Chunk0 : checkRange 0 24 (fun v => decide (VertexMemberProps 1 v)) = true := by decide
theorem member1Chunk1 : checkRange 24 24 (fun v => decide (VertexMemberProps 1 v)) = true := by decide
theorem member1Chunk2 : checkRange 48 24 (fun v => decide (VertexMemberProps 1 v)) = true := by decide
theorem member1Chunk3 : checkRange 72 24 (fun v => decide (VertexMemberProps 1 v)) = true := by decide
theorem member1Chunk4 : checkRange 96 24 (fun v => decide (VertexMemberProps 1 v)) = true := by decide
theorem member1Chunk5 : checkRange 120 24 (fun v => decide (VertexMemberProps 1 v)) = true := by decide
theorem member1Chunk6 : checkRange 144 24 (fun v => decide (VertexMemberProps 1 v)) = true := by decide
theorem member1Chunk7 : checkRange 168 24 (fun v => decide (VertexMemberProps 1 v)) = true := by decide
theorem member1Chunk8 : checkRange 192 24 (fun v => decide (VertexMemberProps 1 v)) = true := by decide
theorem member1Chunk9 : checkRange 216 24 (fun v => decide (VertexMemberProps 1 v)) = true := by decide
theorem member1Chunk10 : checkRange 240 24 (fun v => decide (VertexMemberProps 1 v)) = true := by decide
theorem member1Chunk11 : checkRange 264 24 (fun v => decide (VertexMemberProps 1 v)) = true := by decide
theorem member1Chunk12 : checkRange 288 18 (fun v => decide (VertexMemberProps 1 v)) = true := by decide

theorem member1_valid (i : Nat) (hi : i < 306) : ((fun v => decide (VertexMemberProps 1 v))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound member1Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound member1Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound member1Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound member1Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound member1Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound member1Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound member1Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound member1Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound member1Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound member1Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound member1Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound member1Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound member1Chunk12 (by omega) (by omega)

theorem nodes2Chunk0 : checkRange 0 24 (fun j => decide (NodeProps 2 j)) = true := by decide
theorem nodes2Chunk1 : checkRange 24 24 (fun j => decide (NodeProps 2 j)) = true := by decide
theorem nodes2Chunk2 : checkRange 48 24 (fun j => decide (NodeProps 2 j)) = true := by decide
theorem nodes2Chunk3 : checkRange 72 9 (fun j => decide (NodeProps 2 j)) = true := by decide

theorem nodes2_valid (i : Nat) (hi : i < 81) : ((fun j => decide (NodeProps 2 j))) i = true := by
  by_cases h0 : i < 48
  ·
      by_cases h1 : i < 24
      ·
          exact checkRange_sound nodes2Chunk0 (by omega) (by omega)
      ·
          exact checkRange_sound nodes2Chunk1 (by omega) (by omega)
  ·
      by_cases h2 : i < 72
      ·
          exact checkRange_sound nodes2Chunk2 (by omega) (by omega)
      ·
          exact checkRange_sound nodes2Chunk3 (by omega) (by omega)

theorem steps2Chunk0 : checkRange 0 32 (fun j => decide (StepProps 2 j)) = true := by decide
theorem steps2Chunk1 : checkRange 32 32 (fun j => decide (StepProps 2 j)) = true := by decide
theorem steps2Chunk2 : checkRange 64 16 (fun j => decide (StepProps 2 j)) = true := by decide

theorem steps2_valid (i : Nat) (hi : i < 80) : ((fun j => decide (StepProps 2 j))) i = true := by
  by_cases h0 : i < 32
  ·
      exact checkRange_sound steps2Chunk0 (by omega) (by omega)
  ·
      by_cases h1 : i < 64
      ·
          exact checkRange_sound steps2Chunk1 (by omega) (by omega)
      ·
          exact checkRange_sound steps2Chunk2 (by omega) (by omega)

theorem member2Chunk0 : checkRange 0 24 (fun v => decide (VertexMemberProps 2 v)) = true := by decide
theorem member2Chunk1 : checkRange 24 24 (fun v => decide (VertexMemberProps 2 v)) = true := by decide
theorem member2Chunk2 : checkRange 48 24 (fun v => decide (VertexMemberProps 2 v)) = true := by decide
theorem member2Chunk3 : checkRange 72 24 (fun v => decide (VertexMemberProps 2 v)) = true := by decide
theorem member2Chunk4 : checkRange 96 24 (fun v => decide (VertexMemberProps 2 v)) = true := by decide
theorem member2Chunk5 : checkRange 120 24 (fun v => decide (VertexMemberProps 2 v)) = true := by decide
theorem member2Chunk6 : checkRange 144 24 (fun v => decide (VertexMemberProps 2 v)) = true := by decide
theorem member2Chunk7 : checkRange 168 24 (fun v => decide (VertexMemberProps 2 v)) = true := by decide
theorem member2Chunk8 : checkRange 192 24 (fun v => decide (VertexMemberProps 2 v)) = true := by decide
theorem member2Chunk9 : checkRange 216 24 (fun v => decide (VertexMemberProps 2 v)) = true := by decide
theorem member2Chunk10 : checkRange 240 24 (fun v => decide (VertexMemberProps 2 v)) = true := by decide
theorem member2Chunk11 : checkRange 264 24 (fun v => decide (VertexMemberProps 2 v)) = true := by decide
theorem member2Chunk12 : checkRange 288 18 (fun v => decide (VertexMemberProps 2 v)) = true := by decide

theorem member2_valid (i : Nat) (hi : i < 306) : ((fun v => decide (VertexMemberProps 2 v))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound member2Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound member2Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound member2Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound member2Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound member2Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound member2Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound member2Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound member2Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound member2Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound member2Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound member2Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound member2Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound member2Chunk12 (by omega) (by omega)

theorem nodes3Chunk0 : checkRange 0 24 (fun j => decide (NodeProps 3 j)) = true := by decide
theorem nodes3Chunk1 : checkRange 24 24 (fun j => decide (NodeProps 3 j)) = true := by decide
theorem nodes3Chunk2 : checkRange 48 24 (fun j => decide (NodeProps 3 j)) = true := by decide
theorem nodes3Chunk3 : checkRange 72 24 (fun j => decide (NodeProps 3 j)) = true := by decide
theorem nodes3Chunk4 : checkRange 96 24 (fun j => decide (NodeProps 3 j)) = true := by decide
theorem nodes3Chunk5 : checkRange 120 5 (fun j => decide (NodeProps 3 j)) = true := by decide

theorem nodes3_valid (i : Nat) (hi : i < 125) : ((fun j => decide (NodeProps 3 j))) i = true := by
  by_cases h0 : i < 72
  ·
      by_cases h1 : i < 24
      ·
          exact checkRange_sound nodes3Chunk0 (by omega) (by omega)
      ·
          by_cases h2 : i < 48
          ·
              exact checkRange_sound nodes3Chunk1 (by omega) (by omega)
          ·
              exact checkRange_sound nodes3Chunk2 (by omega) (by omega)
  ·
      by_cases h3 : i < 96
      ·
          exact checkRange_sound nodes3Chunk3 (by omega) (by omega)
      ·
          by_cases h4 : i < 120
          ·
              exact checkRange_sound nodes3Chunk4 (by omega) (by omega)
          ·
              exact checkRange_sound nodes3Chunk5 (by omega) (by omega)

theorem steps3Chunk0 : checkRange 0 32 (fun j => decide (StepProps 3 j)) = true := by decide
theorem steps3Chunk1 : checkRange 32 32 (fun j => decide (StepProps 3 j)) = true := by decide
theorem steps3Chunk2 : checkRange 64 32 (fun j => decide (StepProps 3 j)) = true := by decide
theorem steps3Chunk3 : checkRange 96 28 (fun j => decide (StepProps 3 j)) = true := by decide

theorem steps3_valid (i : Nat) (hi : i < 124) : ((fun j => decide (StepProps 3 j))) i = true := by
  by_cases h0 : i < 64
  ·
      by_cases h1 : i < 32
      ·
          exact checkRange_sound steps3Chunk0 (by omega) (by omega)
      ·
          exact checkRange_sound steps3Chunk1 (by omega) (by omega)
  ·
      by_cases h2 : i < 96
      ·
          exact checkRange_sound steps3Chunk2 (by omega) (by omega)
      ·
          exact checkRange_sound steps3Chunk3 (by omega) (by omega)

theorem member3Chunk0 : checkRange 0 24 (fun v => decide (VertexMemberProps 3 v)) = true := by decide
theorem member3Chunk1 : checkRange 24 24 (fun v => decide (VertexMemberProps 3 v)) = true := by decide
theorem member3Chunk2 : checkRange 48 24 (fun v => decide (VertexMemberProps 3 v)) = true := by decide
theorem member3Chunk3 : checkRange 72 24 (fun v => decide (VertexMemberProps 3 v)) = true := by decide
theorem member3Chunk4 : checkRange 96 24 (fun v => decide (VertexMemberProps 3 v)) = true := by decide
theorem member3Chunk5 : checkRange 120 24 (fun v => decide (VertexMemberProps 3 v)) = true := by decide
theorem member3Chunk6 : checkRange 144 24 (fun v => decide (VertexMemberProps 3 v)) = true := by decide
theorem member3Chunk7 : checkRange 168 24 (fun v => decide (VertexMemberProps 3 v)) = true := by decide
theorem member3Chunk8 : checkRange 192 24 (fun v => decide (VertexMemberProps 3 v)) = true := by decide
theorem member3Chunk9 : checkRange 216 24 (fun v => decide (VertexMemberProps 3 v)) = true := by decide
theorem member3Chunk10 : checkRange 240 24 (fun v => decide (VertexMemberProps 3 v)) = true := by decide
theorem member3Chunk11 : checkRange 264 24 (fun v => decide (VertexMemberProps 3 v)) = true := by decide
theorem member3Chunk12 : checkRange 288 18 (fun v => decide (VertexMemberProps 3 v)) = true := by decide

theorem member3_valid (i : Nat) (hi : i < 306) : ((fun v => decide (VertexMemberProps 3 v))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound member3Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound member3Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound member3Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound member3Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound member3Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound member3Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound member3Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound member3Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound member3Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound member3Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound member3Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound member3Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound member3Chunk12 (by omega) (by omega)

theorem nodes4Chunk0 : checkRange 0 24 (fun j => decide (NodeProps 4 j)) = true := by decide
theorem nodes4Chunk1 : checkRange 24 24 (fun j => decide (NodeProps 4 j)) = true := by decide
theorem nodes4Chunk2 : checkRange 48 24 (fun j => decide (NodeProps 4 j)) = true := by decide
theorem nodes4Chunk3 : checkRange 72 24 (fun j => decide (NodeProps 4 j)) = true := by decide
theorem nodes4Chunk4 : checkRange 96 24 (fun j => decide (NodeProps 4 j)) = true := by decide
theorem nodes4Chunk5 : checkRange 120 24 (fun j => decide (NodeProps 4 j)) = true := by decide
theorem nodes4Chunk6 : checkRange 144 24 (fun j => decide (NodeProps 4 j)) = true := by decide
theorem nodes4Chunk7 : checkRange 168 24 (fun j => decide (NodeProps 4 j)) = true := by decide
theorem nodes4Chunk8 : checkRange 192 24 (fun j => decide (NodeProps 4 j)) = true := by decide
theorem nodes4Chunk9 : checkRange 216 24 (fun j => decide (NodeProps 4 j)) = true := by decide
theorem nodes4Chunk10 : checkRange 240 9 (fun j => decide (NodeProps 4 j)) = true := by decide

theorem nodes4_valid (i : Nat) (hi : i < 249) : ((fun j => decide (NodeProps 4 j))) i = true := by
  by_cases h0 : i < 120
  ·
      by_cases h1 : i < 48
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound nodes4Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound nodes4Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i < 72
          ·
              exact checkRange_sound nodes4Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i < 96
              ·
                  exact checkRange_sound nodes4Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes4Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i < 192
      ·
          by_cases h6 : i < 144
          ·
              exact checkRange_sound nodes4Chunk5 (by omega) (by omega)
          ·
              by_cases h7 : i < 168
              ·
                  exact checkRange_sound nodes4Chunk6 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes4Chunk7 (by omega) (by omega)
      ·
          by_cases h8 : i < 216
          ·
              exact checkRange_sound nodes4Chunk8 (by omega) (by omega)
          ·
              by_cases h9 : i < 240
              ·
                  exact checkRange_sound nodes4Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes4Chunk10 (by omega) (by omega)

theorem steps4Chunk0 : checkRange 0 32 (fun j => decide (StepProps 4 j)) = true := by decide
theorem steps4Chunk1 : checkRange 32 32 (fun j => decide (StepProps 4 j)) = true := by decide
theorem steps4Chunk2 : checkRange 64 32 (fun j => decide (StepProps 4 j)) = true := by decide
theorem steps4Chunk3 : checkRange 96 32 (fun j => decide (StepProps 4 j)) = true := by decide
theorem steps4Chunk4 : checkRange 128 32 (fun j => decide (StepProps 4 j)) = true := by decide
theorem steps4Chunk5 : checkRange 160 32 (fun j => decide (StepProps 4 j)) = true := by decide
theorem steps4Chunk6 : checkRange 192 32 (fun j => decide (StepProps 4 j)) = true := by decide
theorem steps4Chunk7 : checkRange 224 24 (fun j => decide (StepProps 4 j)) = true := by decide

theorem steps4_valid (i : Nat) (hi : i < 248) : ((fun j => decide (StepProps 4 j))) i = true := by
  by_cases h0 : i < 128
  ·
      by_cases h1 : i < 64
      ·
          by_cases h2 : i < 32
          ·
              exact checkRange_sound steps4Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound steps4Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i < 96
          ·
              exact checkRange_sound steps4Chunk2 (by omega) (by omega)
          ·
              exact checkRange_sound steps4Chunk3 (by omega) (by omega)
  ·
      by_cases h4 : i < 192
      ·
          by_cases h5 : i < 160
          ·
              exact checkRange_sound steps4Chunk4 (by omega) (by omega)
          ·
              exact checkRange_sound steps4Chunk5 (by omega) (by omega)
      ·
          by_cases h6 : i < 224
          ·
              exact checkRange_sound steps4Chunk6 (by omega) (by omega)
          ·
              exact checkRange_sound steps4Chunk7 (by omega) (by omega)

theorem member4Chunk0 : checkRange 0 24 (fun v => decide (VertexMemberProps 4 v)) = true := by decide
theorem member4Chunk1 : checkRange 24 24 (fun v => decide (VertexMemberProps 4 v)) = true := by decide
theorem member4Chunk2 : checkRange 48 24 (fun v => decide (VertexMemberProps 4 v)) = true := by decide
theorem member4Chunk3 : checkRange 72 24 (fun v => decide (VertexMemberProps 4 v)) = true := by decide
theorem member4Chunk4 : checkRange 96 24 (fun v => decide (VertexMemberProps 4 v)) = true := by decide
theorem member4Chunk5 : checkRange 120 24 (fun v => decide (VertexMemberProps 4 v)) = true := by decide
theorem member4Chunk6 : checkRange 144 24 (fun v => decide (VertexMemberProps 4 v)) = true := by decide
theorem member4Chunk7 : checkRange 168 24 (fun v => decide (VertexMemberProps 4 v)) = true := by decide
theorem member4Chunk8 : checkRange 192 24 (fun v => decide (VertexMemberProps 4 v)) = true := by decide
theorem member4Chunk9 : checkRange 216 24 (fun v => decide (VertexMemberProps 4 v)) = true := by decide
theorem member4Chunk10 : checkRange 240 24 (fun v => decide (VertexMemberProps 4 v)) = true := by decide
theorem member4Chunk11 : checkRange 264 24 (fun v => decide (VertexMemberProps 4 v)) = true := by decide
theorem member4Chunk12 : checkRange 288 18 (fun v => decide (VertexMemberProps 4 v)) = true := by decide

theorem member4_valid (i : Nat) (hi : i < 306) : ((fun v => decide (VertexMemberProps 4 v))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound member4Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound member4Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound member4Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound member4Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound member4Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound member4Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound member4Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound member4Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound member4Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound member4Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound member4Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound member4Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound member4Chunk12 (by omega) (by omega)

theorem nodes5Chunk0 : checkRange 0 24 (fun j => decide (NodeProps 5 j)) = true := by decide
theorem nodes5Chunk1 : checkRange 24 24 (fun j => decide (NodeProps 5 j)) = true := by decide
theorem nodes5Chunk2 : checkRange 48 24 (fun j => decide (NodeProps 5 j)) = true := by decide
theorem nodes5Chunk3 : checkRange 72 24 (fun j => decide (NodeProps 5 j)) = true := by decide
theorem nodes5Chunk4 : checkRange 96 24 (fun j => decide (NodeProps 5 j)) = true := by decide
theorem nodes5Chunk5 : checkRange 120 24 (fun j => decide (NodeProps 5 j)) = true := by decide
theorem nodes5Chunk6 : checkRange 144 24 (fun j => decide (NodeProps 5 j)) = true := by decide
theorem nodes5Chunk7 : checkRange 168 24 (fun j => decide (NodeProps 5 j)) = true := by decide
theorem nodes5Chunk8 : checkRange 192 13 (fun j => decide (NodeProps 5 j)) = true := by decide

theorem nodes5_valid (i : Nat) (hi : i < 205) : ((fun j => decide (NodeProps 5 j))) i = true := by
  by_cases h0 : i < 96
  ·
      by_cases h1 : i < 48
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound nodes5Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound nodes5Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i < 72
          ·
              exact checkRange_sound nodes5Chunk2 (by omega) (by omega)
          ·
              exact checkRange_sound nodes5Chunk3 (by omega) (by omega)
  ·
      by_cases h4 : i < 144
      ·
          by_cases h5 : i < 120
          ·
              exact checkRange_sound nodes5Chunk4 (by omega) (by omega)
          ·
              exact checkRange_sound nodes5Chunk5 (by omega) (by omega)
      ·
          by_cases h6 : i < 168
          ·
              exact checkRange_sound nodes5Chunk6 (by omega) (by omega)
          ·
              by_cases h7 : i < 192
              ·
                  exact checkRange_sound nodes5Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes5Chunk8 (by omega) (by omega)

theorem steps5Chunk0 : checkRange 0 32 (fun j => decide (StepProps 5 j)) = true := by decide
theorem steps5Chunk1 : checkRange 32 32 (fun j => decide (StepProps 5 j)) = true := by decide
theorem steps5Chunk2 : checkRange 64 32 (fun j => decide (StepProps 5 j)) = true := by decide
theorem steps5Chunk3 : checkRange 96 32 (fun j => decide (StepProps 5 j)) = true := by decide
theorem steps5Chunk4 : checkRange 128 32 (fun j => decide (StepProps 5 j)) = true := by decide
theorem steps5Chunk5 : checkRange 160 32 (fun j => decide (StepProps 5 j)) = true := by decide
theorem steps5Chunk6 : checkRange 192 12 (fun j => decide (StepProps 5 j)) = true := by decide

theorem steps5_valid (i : Nat) (hi : i < 204) : ((fun j => decide (StepProps 5 j))) i = true := by
  by_cases h0 : i < 96
  ·
      by_cases h1 : i < 32
      ·
          exact checkRange_sound steps5Chunk0 (by omega) (by omega)
      ·
          by_cases h2 : i < 64
          ·
              exact checkRange_sound steps5Chunk1 (by omega) (by omega)
          ·
              exact checkRange_sound steps5Chunk2 (by omega) (by omega)
  ·
      by_cases h3 : i < 160
      ·
          by_cases h4 : i < 128
          ·
              exact checkRange_sound steps5Chunk3 (by omega) (by omega)
          ·
              exact checkRange_sound steps5Chunk4 (by omega) (by omega)
      ·
          by_cases h5 : i < 192
          ·
              exact checkRange_sound steps5Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound steps5Chunk6 (by omega) (by omega)

theorem member5Chunk0 : checkRange 0 24 (fun v => decide (VertexMemberProps 5 v)) = true := by decide
theorem member5Chunk1 : checkRange 24 24 (fun v => decide (VertexMemberProps 5 v)) = true := by decide
theorem member5Chunk2 : checkRange 48 24 (fun v => decide (VertexMemberProps 5 v)) = true := by decide
theorem member5Chunk3 : checkRange 72 24 (fun v => decide (VertexMemberProps 5 v)) = true := by decide
theorem member5Chunk4 : checkRange 96 24 (fun v => decide (VertexMemberProps 5 v)) = true := by decide
theorem member5Chunk5 : checkRange 120 24 (fun v => decide (VertexMemberProps 5 v)) = true := by decide
theorem member5Chunk6 : checkRange 144 24 (fun v => decide (VertexMemberProps 5 v)) = true := by decide
theorem member5Chunk7 : checkRange 168 24 (fun v => decide (VertexMemberProps 5 v)) = true := by decide
theorem member5Chunk8 : checkRange 192 24 (fun v => decide (VertexMemberProps 5 v)) = true := by decide
theorem member5Chunk9 : checkRange 216 24 (fun v => decide (VertexMemberProps 5 v)) = true := by decide
theorem member5Chunk10 : checkRange 240 24 (fun v => decide (VertexMemberProps 5 v)) = true := by decide
theorem member5Chunk11 : checkRange 264 24 (fun v => decide (VertexMemberProps 5 v)) = true := by decide
theorem member5Chunk12 : checkRange 288 18 (fun v => decide (VertexMemberProps 5 v)) = true := by decide

theorem member5_valid (i : Nat) (hi : i < 306) : ((fun v => decide (VertexMemberProps 5 v))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound member5Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound member5Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound member5Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound member5Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound member5Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound member5Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound member5Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound member5Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound member5Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound member5Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound member5Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound member5Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound member5Chunk12 (by omega) (by omega)

theorem nodes6Chunk0 : checkRange 0 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk1 : checkRange 24 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk2 : checkRange 48 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk3 : checkRange 72 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk4 : checkRange 96 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk5 : checkRange 120 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk6 : checkRange 144 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk7 : checkRange 168 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk8 : checkRange 192 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk9 : checkRange 216 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk10 : checkRange 240 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk11 : checkRange 264 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk12 : checkRange 288 24 (fun j => decide (NodeProps 6 j)) = true := by decide
theorem nodes6Chunk13 : checkRange 312 17 (fun j => decide (NodeProps 6 j)) = true := by decide

theorem nodes6_valid (i : Nat) (hi : i < 329) : ((fun j => decide (NodeProps 6 j))) i = true := by
  by_cases h0 : i < 168
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound nodes6Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound nodes6Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes6Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 120
          ·
              by_cases h5 : i < 96
              ·
                  exact checkRange_sound nodes6Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes6Chunk4 (by omega) (by omega)
          ·
              by_cases h6 : i < 144
              ·
                  exact checkRange_sound nodes6Chunk5 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes6Chunk6 (by omega) (by omega)
  ·
      by_cases h7 : i < 240
      ·
          by_cases h8 : i < 192
          ·
              exact checkRange_sound nodes6Chunk7 (by omega) (by omega)
          ·
              by_cases h9 : i < 216
              ·
                  exact checkRange_sound nodes6Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes6Chunk9 (by omega) (by omega)
      ·
          by_cases h10 : i < 288
          ·
              by_cases h11 : i < 264
              ·
                  exact checkRange_sound nodes6Chunk10 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes6Chunk11 (by omega) (by omega)
          ·
              by_cases h12 : i < 312
              ·
                  exact checkRange_sound nodes6Chunk12 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes6Chunk13 (by omega) (by omega)

theorem steps6Chunk0 : checkRange 0 32 (fun j => decide (StepProps 6 j)) = true := by decide
theorem steps6Chunk1 : checkRange 32 32 (fun j => decide (StepProps 6 j)) = true := by decide
theorem steps6Chunk2 : checkRange 64 32 (fun j => decide (StepProps 6 j)) = true := by decide
theorem steps6Chunk3 : checkRange 96 32 (fun j => decide (StepProps 6 j)) = true := by decide
theorem steps6Chunk4 : checkRange 128 32 (fun j => decide (StepProps 6 j)) = true := by decide
theorem steps6Chunk5 : checkRange 160 32 (fun j => decide (StepProps 6 j)) = true := by decide
theorem steps6Chunk6 : checkRange 192 32 (fun j => decide (StepProps 6 j)) = true := by decide
theorem steps6Chunk7 : checkRange 224 32 (fun j => decide (StepProps 6 j)) = true := by decide
theorem steps6Chunk8 : checkRange 256 32 (fun j => decide (StepProps 6 j)) = true := by decide
theorem steps6Chunk9 : checkRange 288 32 (fun j => decide (StepProps 6 j)) = true := by decide
theorem steps6Chunk10 : checkRange 320 8 (fun j => decide (StepProps 6 j)) = true := by decide

theorem steps6_valid (i : Nat) (hi : i < 328) : ((fun j => decide (StepProps 6 j))) i = true := by
  by_cases h0 : i < 160
  ·
      by_cases h1 : i < 64
      ·
          by_cases h2 : i < 32
          ·
              exact checkRange_sound steps6Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound steps6Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i < 96
          ·
              exact checkRange_sound steps6Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i < 128
              ·
                  exact checkRange_sound steps6Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound steps6Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i < 256
      ·
          by_cases h6 : i < 192
          ·
              exact checkRange_sound steps6Chunk5 (by omega) (by omega)
          ·
              by_cases h7 : i < 224
              ·
                  exact checkRange_sound steps6Chunk6 (by omega) (by omega)
              ·
                  exact checkRange_sound steps6Chunk7 (by omega) (by omega)
      ·
          by_cases h8 : i < 288
          ·
              exact checkRange_sound steps6Chunk8 (by omega) (by omega)
          ·
              by_cases h9 : i < 320
              ·
                  exact checkRange_sound steps6Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound steps6Chunk10 (by omega) (by omega)

theorem member6Chunk0 : checkRange 0 24 (fun v => decide (VertexMemberProps 6 v)) = true := by decide
theorem member6Chunk1 : checkRange 24 24 (fun v => decide (VertexMemberProps 6 v)) = true := by decide
theorem member6Chunk2 : checkRange 48 24 (fun v => decide (VertexMemberProps 6 v)) = true := by decide
theorem member6Chunk3 : checkRange 72 24 (fun v => decide (VertexMemberProps 6 v)) = true := by decide
theorem member6Chunk4 : checkRange 96 24 (fun v => decide (VertexMemberProps 6 v)) = true := by decide
theorem member6Chunk5 : checkRange 120 24 (fun v => decide (VertexMemberProps 6 v)) = true := by decide
theorem member6Chunk6 : checkRange 144 24 (fun v => decide (VertexMemberProps 6 v)) = true := by decide
theorem member6Chunk7 : checkRange 168 24 (fun v => decide (VertexMemberProps 6 v)) = true := by decide
theorem member6Chunk8 : checkRange 192 24 (fun v => decide (VertexMemberProps 6 v)) = true := by decide
theorem member6Chunk9 : checkRange 216 24 (fun v => decide (VertexMemberProps 6 v)) = true := by decide
theorem member6Chunk10 : checkRange 240 24 (fun v => decide (VertexMemberProps 6 v)) = true := by decide
theorem member6Chunk11 : checkRange 264 24 (fun v => decide (VertexMemberProps 6 v)) = true := by decide
theorem member6Chunk12 : checkRange 288 18 (fun v => decide (VertexMemberProps 6 v)) = true := by decide

theorem member6_valid (i : Nat) (hi : i < 306) : ((fun v => decide (VertexMemberProps 6 v))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound member6Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound member6Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound member6Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound member6Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound member6Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound member6Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound member6Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound member6Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound member6Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound member6Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound member6Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound member6Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound member6Chunk12 (by omega) (by omega)

theorem nodes7Chunk0 : checkRange 0 24 (fun j => decide (NodeProps 7 j)) = true := by decide
theorem nodes7Chunk1 : checkRange 24 24 (fun j => decide (NodeProps 7 j)) = true := by decide
theorem nodes7Chunk2 : checkRange 48 24 (fun j => decide (NodeProps 7 j)) = true := by decide
theorem nodes7Chunk3 : checkRange 72 24 (fun j => decide (NodeProps 7 j)) = true := by decide
theorem nodes7Chunk4 : checkRange 96 24 (fun j => decide (NodeProps 7 j)) = true := by decide
theorem nodes7Chunk5 : checkRange 120 24 (fun j => decide (NodeProps 7 j)) = true := by decide
theorem nodes7Chunk6 : checkRange 144 24 (fun j => decide (NodeProps 7 j)) = true := by decide
theorem nodes7Chunk7 : checkRange 168 24 (fun j => decide (NodeProps 7 j)) = true := by decide
theorem nodes7Chunk8 : checkRange 192 24 (fun j => decide (NodeProps 7 j)) = true := by decide
theorem nodes7Chunk9 : checkRange 216 24 (fun j => decide (NodeProps 7 j)) = true := by decide
theorem nodes7Chunk10 : checkRange 240 24 (fun j => decide (NodeProps 7 j)) = true := by decide
theorem nodes7Chunk11 : checkRange 264 24 (fun j => decide (NodeProps 7 j)) = true := by decide
theorem nodes7Chunk12 : checkRange 288 21 (fun j => decide (NodeProps 7 j)) = true := by decide

theorem nodes7_valid (i : Nat) (hi : i < 309) : ((fun j => decide (NodeProps 7 j))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound nodes7Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound nodes7Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes7Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound nodes7Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound nodes7Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes7Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound nodes7Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound nodes7Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes7Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound nodes7Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes7Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound nodes7Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes7Chunk12 (by omega) (by omega)

theorem steps7Chunk0 : checkRange 0 32 (fun j => decide (StepProps 7 j)) = true := by decide
theorem steps7Chunk1 : checkRange 32 32 (fun j => decide (StepProps 7 j)) = true := by decide
theorem steps7Chunk2 : checkRange 64 32 (fun j => decide (StepProps 7 j)) = true := by decide
theorem steps7Chunk3 : checkRange 96 32 (fun j => decide (StepProps 7 j)) = true := by decide
theorem steps7Chunk4 : checkRange 128 32 (fun j => decide (StepProps 7 j)) = true := by decide
theorem steps7Chunk5 : checkRange 160 32 (fun j => decide (StepProps 7 j)) = true := by decide
theorem steps7Chunk6 : checkRange 192 32 (fun j => decide (StepProps 7 j)) = true := by decide
theorem steps7Chunk7 : checkRange 224 32 (fun j => decide (StepProps 7 j)) = true := by decide
theorem steps7Chunk8 : checkRange 256 32 (fun j => decide (StepProps 7 j)) = true := by decide
theorem steps7Chunk9 : checkRange 288 20 (fun j => decide (StepProps 7 j)) = true := by decide

theorem steps7_valid (i : Nat) (hi : i < 308) : ((fun j => decide (StepProps 7 j))) i = true := by
  by_cases h0 : i < 160
  ·
      by_cases h1 : i < 64
      ·
          by_cases h2 : i < 32
          ·
              exact checkRange_sound steps7Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound steps7Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i < 96
          ·
              exact checkRange_sound steps7Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i < 128
              ·
                  exact checkRange_sound steps7Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound steps7Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i < 224
      ·
          by_cases h6 : i < 192
          ·
              exact checkRange_sound steps7Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound steps7Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i < 256
          ·
              exact checkRange_sound steps7Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i < 288
              ·
                  exact checkRange_sound steps7Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound steps7Chunk9 (by omega) (by omega)

theorem member7Chunk0 : checkRange 0 24 (fun v => decide (VertexMemberProps 7 v)) = true := by decide
theorem member7Chunk1 : checkRange 24 24 (fun v => decide (VertexMemberProps 7 v)) = true := by decide
theorem member7Chunk2 : checkRange 48 24 (fun v => decide (VertexMemberProps 7 v)) = true := by decide
theorem member7Chunk3 : checkRange 72 24 (fun v => decide (VertexMemberProps 7 v)) = true := by decide
theorem member7Chunk4 : checkRange 96 24 (fun v => decide (VertexMemberProps 7 v)) = true := by decide
theorem member7Chunk5 : checkRange 120 24 (fun v => decide (VertexMemberProps 7 v)) = true := by decide
theorem member7Chunk6 : checkRange 144 24 (fun v => decide (VertexMemberProps 7 v)) = true := by decide
theorem member7Chunk7 : checkRange 168 24 (fun v => decide (VertexMemberProps 7 v)) = true := by decide
theorem member7Chunk8 : checkRange 192 24 (fun v => decide (VertexMemberProps 7 v)) = true := by decide
theorem member7Chunk9 : checkRange 216 24 (fun v => decide (VertexMemberProps 7 v)) = true := by decide
theorem member7Chunk10 : checkRange 240 24 (fun v => decide (VertexMemberProps 7 v)) = true := by decide
theorem member7Chunk11 : checkRange 264 24 (fun v => decide (VertexMemberProps 7 v)) = true := by decide
theorem member7Chunk12 : checkRange 288 18 (fun v => decide (VertexMemberProps 7 v)) = true := by decide

theorem member7_valid (i : Nat) (hi : i < 306) : ((fun v => decide (VertexMemberProps 7 v))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound member7Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound member7Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound member7Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound member7Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound member7Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound member7Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound member7Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound member7Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound member7Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound member7Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound member7Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound member7Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound member7Chunk12 (by omega) (by omega)

theorem nodes8Chunk0 : checkRange 0 24 (fun j => decide (NodeProps 8 j)) = true := by decide
theorem nodes8Chunk1 : checkRange 24 24 (fun j => decide (NodeProps 8 j)) = true := by decide
theorem nodes8Chunk2 : checkRange 48 17 (fun j => decide (NodeProps 8 j)) = true := by decide

theorem nodes8_valid (i : Nat) (hi : i < 65) : ((fun j => decide (NodeProps 8 j))) i = true := by
  by_cases h0 : i < 24
  ·
      exact checkRange_sound nodes8Chunk0 (by omega) (by omega)
  ·
      by_cases h1 : i < 48
      ·
          exact checkRange_sound nodes8Chunk1 (by omega) (by omega)
      ·
          exact checkRange_sound nodes8Chunk2 (by omega) (by omega)

theorem steps8Chunk0 : checkRange 0 32 (fun j => decide (StepProps 8 j)) = true := by decide
theorem steps8Chunk1 : checkRange 32 32 (fun j => decide (StepProps 8 j)) = true := by decide

theorem steps8_valid (i : Nat) (hi : i < 64) : ((fun j => decide (StepProps 8 j))) i = true := by
  by_cases h0 : i < 32
  ·
      exact checkRange_sound steps8Chunk0 (by omega) (by omega)
  ·
      exact checkRange_sound steps8Chunk1 (by omega) (by omega)

theorem member8Chunk0 : checkRange 0 24 (fun v => decide (VertexMemberProps 8 v)) = true := by decide
theorem member8Chunk1 : checkRange 24 24 (fun v => decide (VertexMemberProps 8 v)) = true := by decide
theorem member8Chunk2 : checkRange 48 24 (fun v => decide (VertexMemberProps 8 v)) = true := by decide
theorem member8Chunk3 : checkRange 72 24 (fun v => decide (VertexMemberProps 8 v)) = true := by decide
theorem member8Chunk4 : checkRange 96 24 (fun v => decide (VertexMemberProps 8 v)) = true := by decide
theorem member8Chunk5 : checkRange 120 24 (fun v => decide (VertexMemberProps 8 v)) = true := by decide
theorem member8Chunk6 : checkRange 144 24 (fun v => decide (VertexMemberProps 8 v)) = true := by decide
theorem member8Chunk7 : checkRange 168 24 (fun v => decide (VertexMemberProps 8 v)) = true := by decide
theorem member8Chunk8 : checkRange 192 24 (fun v => decide (VertexMemberProps 8 v)) = true := by decide
theorem member8Chunk9 : checkRange 216 24 (fun v => decide (VertexMemberProps 8 v)) = true := by decide
theorem member8Chunk10 : checkRange 240 24 (fun v => decide (VertexMemberProps 8 v)) = true := by decide
theorem member8Chunk11 : checkRange 264 24 (fun v => decide (VertexMemberProps 8 v)) = true := by decide
theorem member8Chunk12 : checkRange 288 18 (fun v => decide (VertexMemberProps 8 v)) = true := by decide

theorem member8_valid (i : Nat) (hi : i < 306) : ((fun v => decide (VertexMemberProps 8 v))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound member8Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound member8Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound member8Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound member8Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound member8Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound member8Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound member8Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound member8Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound member8Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound member8Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound member8Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound member8Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound member8Chunk12 (by omega) (by omega)

theorem nodes9Chunk0 : checkRange 0 24 (fun j => decide (NodeProps 9 j)) = true := by decide
theorem nodes9Chunk1 : checkRange 24 24 (fun j => decide (NodeProps 9 j)) = true := by decide
theorem nodes9Chunk2 : checkRange 48 24 (fun j => decide (NodeProps 9 j)) = true := by decide
theorem nodes9Chunk3 : checkRange 72 24 (fun j => decide (NodeProps 9 j)) = true := by decide
theorem nodes9Chunk4 : checkRange 96 24 (fun j => decide (NodeProps 9 j)) = true := by decide
theorem nodes9Chunk5 : checkRange 120 24 (fun j => decide (NodeProps 9 j)) = true := by decide
theorem nodes9Chunk6 : checkRange 144 24 (fun j => decide (NodeProps 9 j)) = true := by decide
theorem nodes9Chunk7 : checkRange 168 24 (fun j => decide (NodeProps 9 j)) = true := by decide
theorem nodes9Chunk8 : checkRange 192 24 (fun j => decide (NodeProps 9 j)) = true := by decide
theorem nodes9Chunk9 : checkRange 216 13 (fun j => decide (NodeProps 9 j)) = true := by decide

theorem nodes9_valid (i : Nat) (hi : i < 229) : ((fun j => decide (NodeProps 9 j))) i = true := by
  by_cases h0 : i < 120
  ·
      by_cases h1 : i < 48
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound nodes9Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound nodes9Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i < 72
          ·
              exact checkRange_sound nodes9Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i < 96
              ·
                  exact checkRange_sound nodes9Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes9Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i < 168
      ·
          by_cases h6 : i < 144
          ·
              exact checkRange_sound nodes9Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound nodes9Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i < 192
          ·
              exact checkRange_sound nodes9Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i < 216
              ·
                  exact checkRange_sound nodes9Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes9Chunk9 (by omega) (by omega)

theorem steps9Chunk0 : checkRange 0 32 (fun j => decide (StepProps 9 j)) = true := by decide
theorem steps9Chunk1 : checkRange 32 32 (fun j => decide (StepProps 9 j)) = true := by decide
theorem steps9Chunk2 : checkRange 64 32 (fun j => decide (StepProps 9 j)) = true := by decide
theorem steps9Chunk3 : checkRange 96 32 (fun j => decide (StepProps 9 j)) = true := by decide
theorem steps9Chunk4 : checkRange 128 32 (fun j => decide (StepProps 9 j)) = true := by decide
theorem steps9Chunk5 : checkRange 160 32 (fun j => decide (StepProps 9 j)) = true := by decide
theorem steps9Chunk6 : checkRange 192 32 (fun j => decide (StepProps 9 j)) = true := by decide
theorem steps9Chunk7 : checkRange 224 4 (fun j => decide (StepProps 9 j)) = true := by decide

theorem steps9_valid (i : Nat) (hi : i < 228) : ((fun j => decide (StepProps 9 j))) i = true := by
  by_cases h0 : i < 128
  ·
      by_cases h1 : i < 64
      ·
          by_cases h2 : i < 32
          ·
              exact checkRange_sound steps9Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound steps9Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i < 96
          ·
              exact checkRange_sound steps9Chunk2 (by omega) (by omega)
          ·
              exact checkRange_sound steps9Chunk3 (by omega) (by omega)
  ·
      by_cases h4 : i < 192
      ·
          by_cases h5 : i < 160
          ·
              exact checkRange_sound steps9Chunk4 (by omega) (by omega)
          ·
              exact checkRange_sound steps9Chunk5 (by omega) (by omega)
      ·
          by_cases h6 : i < 224
          ·
              exact checkRange_sound steps9Chunk6 (by omega) (by omega)
          ·
              exact checkRange_sound steps9Chunk7 (by omega) (by omega)

theorem member9Chunk0 : checkRange 0 24 (fun v => decide (VertexMemberProps 9 v)) = true := by decide
theorem member9Chunk1 : checkRange 24 24 (fun v => decide (VertexMemberProps 9 v)) = true := by decide
theorem member9Chunk2 : checkRange 48 24 (fun v => decide (VertexMemberProps 9 v)) = true := by decide
theorem member9Chunk3 : checkRange 72 24 (fun v => decide (VertexMemberProps 9 v)) = true := by decide
theorem member9Chunk4 : checkRange 96 24 (fun v => decide (VertexMemberProps 9 v)) = true := by decide
theorem member9Chunk5 : checkRange 120 24 (fun v => decide (VertexMemberProps 9 v)) = true := by decide
theorem member9Chunk6 : checkRange 144 24 (fun v => decide (VertexMemberProps 9 v)) = true := by decide
theorem member9Chunk7 : checkRange 168 24 (fun v => decide (VertexMemberProps 9 v)) = true := by decide
theorem member9Chunk8 : checkRange 192 24 (fun v => decide (VertexMemberProps 9 v)) = true := by decide
theorem member9Chunk9 : checkRange 216 24 (fun v => decide (VertexMemberProps 9 v)) = true := by decide
theorem member9Chunk10 : checkRange 240 24 (fun v => decide (VertexMemberProps 9 v)) = true := by decide
theorem member9Chunk11 : checkRange 264 24 (fun v => decide (VertexMemberProps 9 v)) = true := by decide
theorem member9Chunk12 : checkRange 288 18 (fun v => decide (VertexMemberProps 9 v)) = true := by decide

theorem member9_valid (i : Nat) (hi : i < 306) : ((fun v => decide (VertexMemberProps 9 v))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound member9Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound member9Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound member9Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound member9Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound member9Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound member9Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound member9Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound member9Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound member9Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound member9Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound member9Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound member9Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound member9Chunk12 (by omega) (by omega)

theorem nodes10Chunk0 : checkRange 0 24 (fun j => decide (NodeProps 10 j)) = true := by decide
theorem nodes10Chunk1 : checkRange 24 24 (fun j => decide (NodeProps 10 j)) = true := by decide
theorem nodes10Chunk2 : checkRange 48 24 (fun j => decide (NodeProps 10 j)) = true := by decide
theorem nodes10Chunk3 : checkRange 72 24 (fun j => decide (NodeProps 10 j)) = true := by decide
theorem nodes10Chunk4 : checkRange 96 24 (fun j => decide (NodeProps 10 j)) = true := by decide
theorem nodes10Chunk5 : checkRange 120 24 (fun j => decide (NodeProps 10 j)) = true := by decide
theorem nodes10Chunk6 : checkRange 144 24 (fun j => decide (NodeProps 10 j)) = true := by decide
theorem nodes10Chunk7 : checkRange 168 24 (fun j => decide (NodeProps 10 j)) = true := by decide
theorem nodes10Chunk8 : checkRange 192 17 (fun j => decide (NodeProps 10 j)) = true := by decide

theorem nodes10_valid (i : Nat) (hi : i < 209) : ((fun j => decide (NodeProps 10 j))) i = true := by
  by_cases h0 : i < 96
  ·
      by_cases h1 : i < 48
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound nodes10Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound nodes10Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i < 72
          ·
              exact checkRange_sound nodes10Chunk2 (by omega) (by omega)
          ·
              exact checkRange_sound nodes10Chunk3 (by omega) (by omega)
  ·
      by_cases h4 : i < 144
      ·
          by_cases h5 : i < 120
          ·
              exact checkRange_sound nodes10Chunk4 (by omega) (by omega)
          ·
              exact checkRange_sound nodes10Chunk5 (by omega) (by omega)
      ·
          by_cases h6 : i < 168
          ·
              exact checkRange_sound nodes10Chunk6 (by omega) (by omega)
          ·
              by_cases h7 : i < 192
              ·
                  exact checkRange_sound nodes10Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound nodes10Chunk8 (by omega) (by omega)

theorem steps10Chunk0 : checkRange 0 32 (fun j => decide (StepProps 10 j)) = true := by decide
theorem steps10Chunk1 : checkRange 32 32 (fun j => decide (StepProps 10 j)) = true := by decide
theorem steps10Chunk2 : checkRange 64 32 (fun j => decide (StepProps 10 j)) = true := by decide
theorem steps10Chunk3 : checkRange 96 32 (fun j => decide (StepProps 10 j)) = true := by decide
theorem steps10Chunk4 : checkRange 128 32 (fun j => decide (StepProps 10 j)) = true := by decide
theorem steps10Chunk5 : checkRange 160 32 (fun j => decide (StepProps 10 j)) = true := by decide
theorem steps10Chunk6 : checkRange 192 16 (fun j => decide (StepProps 10 j)) = true := by decide

theorem steps10_valid (i : Nat) (hi : i < 208) : ((fun j => decide (StepProps 10 j))) i = true := by
  by_cases h0 : i < 96
  ·
      by_cases h1 : i < 32
      ·
          exact checkRange_sound steps10Chunk0 (by omega) (by omega)
      ·
          by_cases h2 : i < 64
          ·
              exact checkRange_sound steps10Chunk1 (by omega) (by omega)
          ·
              exact checkRange_sound steps10Chunk2 (by omega) (by omega)
  ·
      by_cases h3 : i < 160
      ·
          by_cases h4 : i < 128
          ·
              exact checkRange_sound steps10Chunk3 (by omega) (by omega)
          ·
              exact checkRange_sound steps10Chunk4 (by omega) (by omega)
      ·
          by_cases h5 : i < 192
          ·
              exact checkRange_sound steps10Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound steps10Chunk6 (by omega) (by omega)

theorem member10Chunk0 : checkRange 0 24 (fun v => decide (VertexMemberProps 10 v)) = true := by decide
theorem member10Chunk1 : checkRange 24 24 (fun v => decide (VertexMemberProps 10 v)) = true := by decide
theorem member10Chunk2 : checkRange 48 24 (fun v => decide (VertexMemberProps 10 v)) = true := by decide
theorem member10Chunk3 : checkRange 72 24 (fun v => decide (VertexMemberProps 10 v)) = true := by decide
theorem member10Chunk4 : checkRange 96 24 (fun v => decide (VertexMemberProps 10 v)) = true := by decide
theorem member10Chunk5 : checkRange 120 24 (fun v => decide (VertexMemberProps 10 v)) = true := by decide
theorem member10Chunk6 : checkRange 144 24 (fun v => decide (VertexMemberProps 10 v)) = true := by decide
theorem member10Chunk7 : checkRange 168 24 (fun v => decide (VertexMemberProps 10 v)) = true := by decide
theorem member10Chunk8 : checkRange 192 24 (fun v => decide (VertexMemberProps 10 v)) = true := by decide
theorem member10Chunk9 : checkRange 216 24 (fun v => decide (VertexMemberProps 10 v)) = true := by decide
theorem member10Chunk10 : checkRange 240 24 (fun v => decide (VertexMemberProps 10 v)) = true := by decide
theorem member10Chunk11 : checkRange 264 24 (fun v => decide (VertexMemberProps 10 v)) = true := by decide
theorem member10Chunk12 : checkRange 288 18 (fun v => decide (VertexMemberProps 10 v)) = true := by decide

theorem member10_valid (i : Nat) (hi : i < 306) : ((fun v => decide (VertexMemberProps 10 v))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound member10Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound member10Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound member10Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound member10Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound member10Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound member10Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound member10Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound member10Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound member10Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound member10Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound member10Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound member10Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound member10Chunk12 (by omega) (by omega)

theorem nodes11Chunk0 : checkRange 0 24 (fun j => decide (NodeProps 11 j)) = true := by decide
theorem nodes11Chunk1 : checkRange 24 24 (fun j => decide (NodeProps 11 j)) = true := by decide
theorem nodes11Chunk2 : checkRange 48 24 (fun j => decide (NodeProps 11 j)) = true := by decide
theorem nodes11Chunk3 : checkRange 72 24 (fun j => decide (NodeProps 11 j)) = true := by decide
theorem nodes11Chunk4 : checkRange 96 24 (fun j => decide (NodeProps 11 j)) = true := by decide
theorem nodes11Chunk5 : checkRange 120 24 (fun j => decide (NodeProps 11 j)) = true := by decide
theorem nodes11Chunk6 : checkRange 144 24 (fun j => decide (NodeProps 11 j)) = true := by decide
theorem nodes11Chunk7 : checkRange 168 21 (fun j => decide (NodeProps 11 j)) = true := by decide

theorem nodes11_valid (i : Nat) (hi : i < 189) : ((fun j => decide (NodeProps 11 j))) i = true := by
  by_cases h0 : i < 96
  ·
      by_cases h1 : i < 48
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound nodes11Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound nodes11Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i < 72
          ·
              exact checkRange_sound nodes11Chunk2 (by omega) (by omega)
          ·
              exact checkRange_sound nodes11Chunk3 (by omega) (by omega)
  ·
      by_cases h4 : i < 144
      ·
          by_cases h5 : i < 120
          ·
              exact checkRange_sound nodes11Chunk4 (by omega) (by omega)
          ·
              exact checkRange_sound nodes11Chunk5 (by omega) (by omega)
      ·
          by_cases h6 : i < 168
          ·
              exact checkRange_sound nodes11Chunk6 (by omega) (by omega)
          ·
              exact checkRange_sound nodes11Chunk7 (by omega) (by omega)

theorem steps11Chunk0 : checkRange 0 32 (fun j => decide (StepProps 11 j)) = true := by decide
theorem steps11Chunk1 : checkRange 32 32 (fun j => decide (StepProps 11 j)) = true := by decide
theorem steps11Chunk2 : checkRange 64 32 (fun j => decide (StepProps 11 j)) = true := by decide
theorem steps11Chunk3 : checkRange 96 32 (fun j => decide (StepProps 11 j)) = true := by decide
theorem steps11Chunk4 : checkRange 128 32 (fun j => decide (StepProps 11 j)) = true := by decide
theorem steps11Chunk5 : checkRange 160 28 (fun j => decide (StepProps 11 j)) = true := by decide

theorem steps11_valid (i : Nat) (hi : i < 188) : ((fun j => decide (StepProps 11 j))) i = true := by
  by_cases h0 : i < 96
  ·
      by_cases h1 : i < 32
      ·
          exact checkRange_sound steps11Chunk0 (by omega) (by omega)
      ·
          by_cases h2 : i < 64
          ·
              exact checkRange_sound steps11Chunk1 (by omega) (by omega)
          ·
              exact checkRange_sound steps11Chunk2 (by omega) (by omega)
  ·
      by_cases h3 : i < 128
      ·
          exact checkRange_sound steps11Chunk3 (by omega) (by omega)
      ·
          by_cases h4 : i < 160
          ·
              exact checkRange_sound steps11Chunk4 (by omega) (by omega)
          ·
              exact checkRange_sound steps11Chunk5 (by omega) (by omega)

theorem member11Chunk0 : checkRange 0 24 (fun v => decide (VertexMemberProps 11 v)) = true := by decide
theorem member11Chunk1 : checkRange 24 24 (fun v => decide (VertexMemberProps 11 v)) = true := by decide
theorem member11Chunk2 : checkRange 48 24 (fun v => decide (VertexMemberProps 11 v)) = true := by decide
theorem member11Chunk3 : checkRange 72 24 (fun v => decide (VertexMemberProps 11 v)) = true := by decide
theorem member11Chunk4 : checkRange 96 24 (fun v => decide (VertexMemberProps 11 v)) = true := by decide
theorem member11Chunk5 : checkRange 120 24 (fun v => decide (VertexMemberProps 11 v)) = true := by decide
theorem member11Chunk6 : checkRange 144 24 (fun v => decide (VertexMemberProps 11 v)) = true := by decide
theorem member11Chunk7 : checkRange 168 24 (fun v => decide (VertexMemberProps 11 v)) = true := by decide
theorem member11Chunk8 : checkRange 192 24 (fun v => decide (VertexMemberProps 11 v)) = true := by decide
theorem member11Chunk9 : checkRange 216 24 (fun v => decide (VertexMemberProps 11 v)) = true := by decide
theorem member11Chunk10 : checkRange 240 24 (fun v => decide (VertexMemberProps 11 v)) = true := by decide
theorem member11Chunk11 : checkRange 264 24 (fun v => decide (VertexMemberProps 11 v)) = true := by decide
theorem member11Chunk12 : checkRange 288 18 (fun v => decide (VertexMemberProps 11 v)) = true := by decide

theorem member11_valid (i : Nat) (hi : i < 306) : ((fun v => decide (VertexMemberProps 11 v))) i = true := by
  by_cases h0 : i < 144
  ·
      by_cases h1 : i < 72
      ·
          by_cases h2 : i < 24
          ·
              exact checkRange_sound member11Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i < 48
              ·
                  exact checkRange_sound member11Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound member11Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i < 96
          ·
              exact checkRange_sound member11Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i < 120
              ·
                  exact checkRange_sound member11Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound member11Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i < 216
      ·
          by_cases h7 : i < 168
          ·
              exact checkRange_sound member11Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 192
              ·
                  exact checkRange_sound member11Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound member11Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i < 264
          ·
              by_cases h10 : i < 240
              ·
                  exact checkRange_sound member11Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound member11Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i < 288
              ·
                  exact checkRange_sound member11Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound member11Chunk12 (by omega) (by omega)

theorem nodeProps (c j : Nat) (hc : c < 12) (hj : j < (row expandedNodes c).length) : NodeProps c j := by
  by_cases h0 : c=0
  · subst c
    exact of_decide_eq_true (nodes0_valid j (by exact hj))
  ·
    by_cases h1 : c=1
    · subst c
      exact of_decide_eq_true (nodes1_valid j (by exact hj))
    ·
      by_cases h2 : c=2
      · subst c
        exact of_decide_eq_true (nodes2_valid j (by exact hj))
      ·
        by_cases h3 : c=3
        · subst c
          exact of_decide_eq_true (nodes3_valid j (by exact hj))
        ·
          by_cases h4 : c=4
          · subst c
            exact of_decide_eq_true (nodes4_valid j (by exact hj))
          ·
            by_cases h5 : c=5
            · subst c
              exact of_decide_eq_true (nodes5_valid j (by exact hj))
            ·
              by_cases h6 : c=6
              · subst c
                exact of_decide_eq_true (nodes6_valid j (by exact hj))
              ·
                by_cases h7 : c=7
                · subst c
                  exact of_decide_eq_true (nodes7_valid j (by exact hj))
                ·
                  by_cases h8 : c=8
                  · subst c
                    exact of_decide_eq_true (nodes8_valid j (by exact hj))
                  ·
                    by_cases h9 : c=9
                    · subst c
                      exact of_decide_eq_true (nodes9_valid j (by exact hj))
                    ·
                      by_cases h10 : c=10
                      · subst c
                        exact of_decide_eq_true (nodes10_valid j (by exact hj))
                      ·
                        have hlast : c=11 := by omega
                        subst c
                        exact of_decide_eq_true (nodes11_valid j (by exact hj))

theorem stepProps (c j : Nat) (hc : c < 12) (hj : j+1 < (row expandedNodes c).length) : StepProps c j := by
  by_cases h0 : c=0
  · subst c
    exact of_decide_eq_true (steps0_valid j (by change j+1 < 193 at hj; omega))
  ·
    by_cases h1 : c=1
    · subst c
      exact of_decide_eq_true (steps1_valid j (by change j+1 < 285 at hj; omega))
    ·
      by_cases h2 : c=2
      · subst c
        exact of_decide_eq_true (steps2_valid j (by change j+1 < 81 at hj; omega))
      ·
        by_cases h3 : c=3
        · subst c
          exact of_decide_eq_true (steps3_valid j (by change j+1 < 125 at hj; omega))
        ·
          by_cases h4 : c=4
          · subst c
            exact of_decide_eq_true (steps4_valid j (by change j+1 < 249 at hj; omega))
          ·
            by_cases h5 : c=5
            · subst c
              exact of_decide_eq_true (steps5_valid j (by change j+1 < 205 at hj; omega))
            ·
              by_cases h6 : c=6
              · subst c
                exact of_decide_eq_true (steps6_valid j (by change j+1 < 329 at hj; omega))
              ·
                by_cases h7 : c=7
                · subst c
                  exact of_decide_eq_true (steps7_valid j (by change j+1 < 309 at hj; omega))
                ·
                  by_cases h8 : c=8
                  · subst c
                    exact of_decide_eq_true (steps8_valid j (by change j+1 < 65 at hj; omega))
                  ·
                    by_cases h9 : c=9
                    · subst c
                      exact of_decide_eq_true (steps9_valid j (by change j+1 < 229 at hj; omega))
                    ·
                      by_cases h10 : c=10
                      · subst c
                        exact of_decide_eq_true (steps10_valid j (by change j+1 < 209 at hj; omega))
                      ·
                        have hlast : c=11 := by omega
                        subst c
                        exact of_decide_eq_true (steps11_valid j (by change j+1 < 189 at hj; omega))

theorem vertexMemberProps (c v : Nat) (hc : c < 12) (hv : v<306) : VertexMemberProps c v := by
  by_cases h0 : c=0
  · subst c
    exact of_decide_eq_true (member0_valid v (hv))
  ·
    by_cases h1 : c=1
    · subst c
      exact of_decide_eq_true (member1_valid v (hv))
    ·
      by_cases h2 : c=2
      · subst c
        exact of_decide_eq_true (member2_valid v (hv))
      ·
        by_cases h3 : c=3
        · subst c
          exact of_decide_eq_true (member3_valid v (hv))
        ·
          by_cases h4 : c=4
          · subst c
            exact of_decide_eq_true (member4_valid v (hv))
          ·
            by_cases h5 : c=5
            · subst c
              exact of_decide_eq_true (member5_valid v (hv))
            ·
              by_cases h6 : c=6
              · subst c
                exact of_decide_eq_true (member6_valid v (hv))
              ·
                by_cases h7 : c=7
                · subst c
                  exact of_decide_eq_true (member7_valid v (hv))
                ·
                  by_cases h8 : c=8
                  · subst c
                    exact of_decide_eq_true (member8_valid v (hv))
                  ·
                    by_cases h9 : c=9
                    · subst c
                      exact of_decide_eq_true (member9_valid v (hv))
                    ·
                      by_cases h10 : c=10
                      · subst c
                        exact of_decide_eq_true (member10_valid v (hv))
                      ·
                        have hlast : c=11 := by omega
                        subst c
                        exact of_decide_eq_true (member11_valid v (hv))


theorem nodeCount_pos (c : Nat) (hc : c<12) : 1 < (row expandedNodes c).length := by
  have h : checkRange 0 12 (fun x => decide (1 < (row expandedNodes x).length)) = true := by decide
  exact of_decide_eq_true (checkRange_sound h (by omega) (by omega))

theorem endpointCodes (c : Nat) (hc : c<12) :
    node c 0=(ag originalEdges c).1 ∧
    node c ((row expandedNodes c).length-1)=(ag originalEdges c).2 := by
  have h : checkRange 0 12
      (fun x => decide (node x 0=(ag originalEdges x).1 ∧
        node x ((row expandedNodes x).length-1)=(ag originalEdges x).2))=true := by decide
  exact of_decide_eq_true (checkRange_sound h (by omega) (by omega))

#print axioms nodeProps
#print axioms stepProps
#print axioms vertexMemberProps
#print axioms endpointCodes

end HananiTutteGenusThree.Planarization
